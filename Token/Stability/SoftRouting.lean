module

public import Mathlib

@[expose] public section

namespace NERVA.Token.SoftRouting

/-- The gate used by the Token RMS blend, over real scores. -/
noncomputable def gate (center width score : ℝ) : ℝ :=
  Real.sigmoid ((score - center) / width)

theorem gate_nonneg (center width score : ℝ) : 0 ≤ gate center width score :=
  Real.sigmoid_nonneg _

theorem gate_le_one (center width score : ℝ) : gate center width score ≤ 1 :=
  Real.sigmoid_le_one _

/-- The sigmoid derivative has magnitude at most one quarter. -/
theorem sigmoid_slope_bound (x : ℝ) : ‖deriv Real.sigmoid x‖ ≤ 1 / 4 := by
  rw [Real.deriv_sigmoid, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _)))]
  nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

/-- Narrower transition widths increase the worst-case sensitivity to the score. -/
theorem gate_change_le (center width x y : ℝ) (hw : 0 < width) :
    |gate center width y - gate center width x| ≤ (1 / (4 * width)) * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.sigmoid) (s := Set.univ)
    (fun z _ => differentiable_sigmoid z) (fun z _ => sigmoid_slope_bound z)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ ((x - center) / width)) (Set.mem_univ ((y - center) / width))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hd : (y - center) / width - (x - center) / width = (y - x) / width := by ring
  rw [hd, abs_div, abs_of_pos hw] at h
  unfold gate
  calc
    _ ≤ (1 / 4 : ℝ) * (|y - x| / width) := h
    _ = (1 / (4 * width)) * |y - x| := by ring

/-- RMS is the Euclidean norm divided by the square root of the row width. -/
noncomputable def rms {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ / Real.sqrt (n : ℝ)

theorem rms_change_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    |rms y - rms x| ≤ (Real.sqrt (n : ℝ))⁻¹ * dist y x := by
  rw [rms, rms, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    dist_eq_norm, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le y x) (Real.sqrt_nonneg _)

section Blend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex blending as used for Token feature rows. -/
def blend (weight : ℝ) (low high : E) : E :=
  (1 - weight) • low + weight • high

/-- Split the change into the two branch changes and the effect of gate motion. -/
theorem blend_change_le (g₀ g₁ : ℝ) (low₀ high₀ low₁ high₁ : E)
    (h0 : 0 ≤ g₀) (h1 : g₀ ≤ 1) :
    ‖blend g₁ low₁ high₁ - blend g₀ low₀ high₀‖ ≤
      (1 - g₀) * ‖low₁ - low₀‖ + g₀ * ‖high₁ - high₀‖ +
      |g₁ - g₀| * ‖high₁ - low₁‖ := by
  have expand : blend g₁ low₁ high₁ - blend g₀ low₀ high₀ =
      ((1 - g₀) • (low₁ - low₀) + g₀ • (high₁ - high₀)) +
        (g₁ - g₀) • (high₁ - low₁) := by
    unfold blend
    module
  rw [expand]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0,
    abs_of_nonneg (sub_nonneg.mpr h1), le_refl]

/-- The extra contribution of gate motion is the branch disagreement multiplied
by the score perturbation bound and the inverse-width sensitivity. -/
theorem soft_blend_change_le (center width x y : ℝ) (low₀ high₀ low₁ high₁ : E)
    (hw : 0 < width) :
    ‖blend (gate center width y) low₁ high₁ - blend (gate center width x) low₀ high₀‖ ≤
      (1 - gate center width x) * ‖low₁ - low₀‖ +
        gate center width x * ‖high₁ - high₀‖ +
        ((1 / (4 * width)) * |y - x|) * ‖high₁ - low₁‖ := by
  exact (blend_change_le _ _ _ _ _ _ (gate_nonneg _ _ _) (gate_le_one _ _ _)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (gate_change_le center width x y hw) (norm_nonneg _)) _)

/-- A Lipschitz score and two Lipschitz branches with uniformly bounded
disagreement give a Lipschitz adaptive blend in any metric input space. -/
theorem composed_bound {X : Type*} [MetricSpace X]
    (score : X → ℝ) (low high : X → E) (center width L S B : ℝ)
    (hw : 0 < width)
    (hs : ∀ x y, |score y - score x| ≤ S * dist x y)
    (hl : ∀ x y, ‖low y - low x‖ ≤ L * dist x y)
    (hh : ∀ x y, ‖high y - high x‖ ≤ L * dist x y)
    (hb : ∀ x, ‖high x - low x‖ ≤ B) (x y : X) :
    ‖blend (gate center width (score y)) (low y) (high y) -
      blend (gate center width (score x)) (low x) (high x)‖ ≤
      (L + S * B / (4 * width)) * dist x y := by
  let g := gate center width (score x)
  have hn : 0 ≤ g := gate_nonneg _ _ _
  have hc : 0 ≤ 1 - g := sub_nonneg.mpr (gate_le_one _ _ _)
  have hr : 0 ≤ (1 : ℝ) / (4 * width) := by positivity
  have he : 0 ≤ S * dist x y := (abs_nonneg _).trans (hs _ _)
  have hgate :
      (1 / (4 * width)) * |score y - score x| * ‖high y - low y‖ ≤
        (1 / (4 * width)) * (S * dist x y) * B := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs x y) hr)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hb y) (mul_nonneg hr he))
  calc
    _ ≤ (1 - g) * ‖low y - low x‖ + g * ‖high y - high x‖ +
      (1 / (4 * width)) * |score y - score x| * ‖high y - low y‖ :=
      soft_blend_change_le center width (score x) (score y) _ _ _ _ hw
    _ ≤ (1 - g) * (L * dist x y) + g * (L * dist x y) +
      (1 / (4 * width)) * (S * dist x y) * B :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hl x y) hc)
        (mul_le_mul_of_nonneg_left (hh x y) hn)) hgate
    _ = _ := by ring

/-- The specialized bound for fixed-width Token feature rows. -/
theorem rms_composed_bound {n : ℕ} (low high : EuclideanSpace ℝ (Fin n) → E)
    (center width L B : ℝ) (hw : 0 < width)
    (hl : ∀ x y, ‖low y - low x‖ ≤ L * dist x y)
    (hh : ∀ x y, ‖high y - high x‖ ≤ L * dist x y)
    (hb : ∀ x, ‖high x - low x‖ ≤ B) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖blend (gate center width (rms y)) (low y) (high y) -
      blend (gate center width (rms x)) (low x) (high x)‖ ≤
      (L + (Real.sqrt (n : ℝ))⁻¹ * B / (4 * width)) * dist x y :=
  composed_bound rms low high center width L _ B hw
    (fun x y => by simpa only [dist_comm y x] using rms_change_le x y) hl hh hb x y

end Blend
end NERVA.Token.SoftRouting
