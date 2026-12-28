module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sensitivity of a local signed write

The same signed evidence is supplied to both contacts. No condition on
the evidence-independent drive is needed. A difference of release clocks
or of evidence is outside this one-dimensional comparison.
-/

@[expose] public section
namespace NERVA.Dynamics.TraceStability
open Real
noncomputable section

def z (ε s : ℝ) : ℝ := s / (ε + |s|)

theorem z_increasing {ε : ℝ} (hε : 0 < ε) : StrictMono (z ε) := by
  intro x y h
  unfold z
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have he := mul_pos hε (sub_pos.mpr h)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans h.le)]
    nlinarith
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]
  rw [abs_of_nonpos hx, abs_of_nonpos hy]
  nlinarith

private theorem positive_side {ε x y : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (h : x ≤ y) :
    z ε y - z ε x ≤ (y - x) / ε := by
  have hy := hx.trans h
  unfold z
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  have hq : ε * ε ≤ (ε + x) * (ε + y) :=
    mul_le_mul (by linarith) (by linarith) hε.le (by positivity)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h)]

theorem z_bound {ε x y : ℝ} (hε : 0 < ε) (h : x ≤ y) :
    z ε y - z ε x ≤ (y - x) / ε := by
  rcases le_total 0 x with hx | hx
  · exact positive_side hε hx h
  have neg (a : ℝ) : z ε (-a) = -z ε a := by simp [z, neg_div]
  rcases le_total 0 y with hy | hy
  · have l := positive_side hε (le_refl 0) (neg_nonneg.mpr hx)
    have r := positive_side hε (le_refl 0) hy
    have zero : z ε 0 = 0 := by simp [z]
    rw [neg, zero, sub_zero, sub_zero, neg_div] at l
    rw [zero, sub_zero, sub_zero] at r
    rw [sub_div]
    linarith
  have p := positive_side hε (neg_nonneg.mpr hy) (neg_le_neg h)
  rwa [neg, neg, neg_sub_neg, neg_sub_neg] at p

private theorem segment (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (low : Monotone f) (high : ∀ x y, x < y → f y - f x ≤ L * (y - x))
    (x y : ℝ) : ∃ a : ℝ, a ∈ Set.Icc 0 L ∧ f x - f y = a * (x - y) := by
  wlog h : x ≤ y generalizing x y
  · obtain ⟨a, ha, e⟩ := this y x (le_of_not_ge h)
    exact ⟨a, ha, by linarith⟩
  rcases h.eq_or_lt with rfl | lt
  · exact ⟨0, ⟨le_rfl, hL⟩, by ring⟩
  refine ⟨(f y - f x) / (y - x), ⟨div_nonneg (sub_nonneg.mpr (low h))
    (sub_nonneg.mpr h), (div_le_iff₀ (sub_pos.mpr lt)).mpr (high x y lt)⟩, ?_⟩
  rw [show x - y = -(y - x) by ring, mul_neg,
    div_mul_cancel₀ _ (sub_pos.mpr lt).ne']
  ring

private theorem sigmoid_segment (x y : ℝ) :
    ∃ a : ℝ, a ∈ Set.Icc 0 (1/4) ∧ sigmoid x - sigmoid y = a * (x - y) := by
  apply segment sigmoid (1/4) (by norm_num) sigmoid_monotone _ x y
  intro u v h
  obtain ⟨c, _, eq⟩ := exists_hasDerivAt_eq_slope sigmoid
    (fun z => sigmoid z * (1 - sigmoid z)) h continuous_sigmoid.continuousOn
    (fun z _ => hasDerivAt_sigmoid z)
  apply (div_le_iff₀ (sub_pos.mpr h)).mp
  rw [← eq]
  nlinarith [sq_nonneg (sigmoid c - 1 / 2)]

def step (ε c k b e s : ℝ) : ℝ :=
  s + c * e * sigmoid (b - k * e * z ε s)

theorem nonexpansive {ε c k e : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (he : |e| ≤ 1) (budget : c * k ≤ 8 * ε) (b x y : ℝ) :
    |step ε c k b e x - step ε c k b e y| ≤ |x - y| := by
  obtain ⟨u, ⟨hu₀, hu₁⟩, eq⟩ := segment (z ε) (1 / ε) (by positivity)
    (z_increasing hε).monotone (fun a b h => by
      rw [one_div, inv_mul_eq_div]
      exact z_bound hε h.le) x y
  obtain ⟨v, ⟨hv₀,hv₁⟩, ev⟩ := sigmoid_segment (b - k*e*z ε x) (b - k*e*z ε y)
  have he₂ : e ^ 2 ≤ 1 := by
    have := abs_le.mp he
    nlinarith [mul_nonneg (sub_nonneg.mpr this.2) (sub_nonneg.mpr this.1)]
  have up : c*k*e^2*u*v ≤ 2 := by
    calc
      _ ≤ (8*ε)*1*(1/ε)*(1/4) := by gcongr
      _ = 2 := by field_simp; ring
  have h : |1 - c*k*e^2*u*v| ≤ 1 := by
    have h₀ : 0 ≤ c*k*e^2*u*v := by positivity
    rw [abs_le]
    constructor <;> linarith
  have factor : step ε c k b e x - step ε c k b e y =
      (1 - c*k*e^2*u*v) * (x-y) := by
    unfold step
    rw [show z ε x = z ε y + u * (x-y) by linarith] at ev ⊢
    rw [show sigmoid (b - k * e * (z ε y + u * (x - y))) =
      sigmoid (b - k*e*z ε y) + v * (b - k*e*(z ε y + u*(x-y)) - (b - k*e*z ε y))
      by linarith]
    ring
  rw [factor, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

/-- At fixed state, changing the signed evidence also changes the
absolute activity term of the gate. This bound includes both effects. -/
theorem evidence_bound {ε c k e : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (he : |e| ≤ 1) (b g s f : ℝ) :
    |step ε c k (b + g*|e|) e s - step ε c k (b + g*|f|) f s| ≤
      c * (1 + (|g| + k)/4) * |e-f| := by
  let a := b + g*|e| - k*e*z ε s
  let d := b + g*|f| - k*f*z ε s
  have hz : |z ε s| ≤ 1 := by
    rw [z, abs_div, abs_of_pos (show 0 < ε + |s| by positivity),
      div_le_iff₀ (by positivity)]
    linarith
  have score : |a - d| ≤ (|g| + k)*|e-f| := by
    calc
      _ = |g * (|e|-|f|) - k*(e-f)*z ε s| := by dsimp [a,d]; congr 1; ring
      _ ≤ |g * (|e|-|f|)| + |k*(e-f)*z ε s| := abs_sub _ _
      _ ≤ |g| * |e-f| + k * |e-f| * 1 := by
        simp only [abs_mul, abs_of_nonneg hk]
        exact add_le_add (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le e f) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hz (by positivity))
      _ = _ := by ring
  obtain ⟨v, ⟨hv₀,hv₁⟩, ev⟩ := sigmoid_segment a d
  have trans : |sigmoid a - sigmoid d| ≤ 1/4 * ((|g| + k)*|e-f|) := by
    rw [ev, abs_mul, abs_of_nonneg hv₀]
    gcongr
  have hσ : |sigmoid d| ≤ 1 := by
    rw [abs_of_pos (sigmoid_pos _)]
    exact sigmoid_le_one _
  change |(s+c*e*sigmoid a) - (s+c*f*sigmoid d)| ≤ _
  calc
    _ = |c*e*(sigmoid a - sigmoid d) + c*(e-f)*sigmoid d| := by congr 1; ring
    _ ≤ |c*e*(sigmoid a - sigmoid d)| + |c*(e-f)*sigmoid d| := abs_add_le ..
    _ ≤ c * 1 * (1/4 * ((|g| + k)*|e-f|)) + c * |e-f| * 1 := by
      simp only [abs_mul, abs_of_nonneg hc]
      gcongr
    _ = _ := by ring

theorem clip_bound (lo hi x y : ℝ) :
    |max lo (min hi x) - max lo (min hi y)| ≤ |x-y| := by
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  · refine (abs_min_sub_min_le_max ..).trans (max_le ?_ le_rfl)
    rw [sub_self, abs_zero]
    exact abs_nonneg _

end
end NERVA.Dynamics.TraceStability
