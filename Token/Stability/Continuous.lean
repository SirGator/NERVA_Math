/-
# Gain bounds for the continuous iterative runtime

These are real-arithmetic bounds. They distinguish a Lipschitz gate from a
hard threshold or top-k switch, whose selected gate need not be Lipschitz.
-/
import Token.Stability.Contraction

namespace NERVA.Token

noncomputable section

/-- The logistic gate contributes at most one quarter of its score gain. -/
theorem abs_sigmoid_sub_le (x y : ℝ) :
    |Real.sigmoid x - Real.sigmoid y| ≤ (1 / 4 : ℝ) * |x - y| := by
  have bound (z : ℝ) : ‖deriv Real.sigmoid z‖ ≤ (1 / 4 : ℝ) := by
    rw [Real.deriv_sigmoid, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.sigmoid_nonneg z) (sub_nonneg.mpr (Real.sigmoid_le_one z)))]
    nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => differentiableAt_sigmoid) (fun z _ => bound z)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- The runtime's Tanh activation has global gain one. -/
theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have formula (z : ℝ) : Real.tanh z = 2 * Real.sigmoid (2 * z) - 1 := by
    rw [Real.tanh_eq, Real.sigmoid_def]
    have h : Real.exp (-(2 * z)) * Real.exp z = Real.exp (-z) := by
      rw [← Real.exp_add]
      congr 1
      ring
    field_simp [ne_of_gt (add_pos (Real.exp_pos z) (Real.exp_pos (-z))),
      ne_of_gt (add_pos zero_lt_one (Real.exp_pos (-(2 * z))))]
    simp only [mul_comm z (2 : ℝ)]
    linear_combination 2 * h
  rw [formula, formula]
  have hsub : 2 * Real.sigmoid (2 * x) - 1 - (2 * Real.sigmoid (2 * y) - 1) =
      2 * (Real.sigmoid (2 * x) - Real.sigmoid (2 * y)) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ((1 / 4 : ℝ) * |2 * x - 2 * y|) :=
      mul_le_mul_of_nonneg_left (abs_sigmoid_sub_le _ _) (by norm_num)
    _ = _ := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring

/-- Combining two gates in the unit interval adds their gain bounds. Repeated
application covers the product of gate-channel controls on an incoming row. -/
theorem abs_gate_product_sub_le (g g' c c' : ℝ)
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hc' : 0 ≤ c') (hc'₁ : c' ≤ 1) :
    |g * c - g' * c'| ≤ |g - g'| + |c - c'| := by
  rw [show g * c - g' * c' = (g - g') * c' + g * (c - c') by ring]
  calc
    _ ≤ |(g - g') * c'| + |g * (c - c')| := abs_add_le _ _
    _ ≤ |g - g'| * 1 + 1 * |c - c'| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc', abs_of_nonneg hg]
      exact add_le_add (mul_le_mul_of_nonneg_left hc'₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hg₁ (abs_nonneg _))
    _ = _ := by ring

/-- One directed weighted contribution with a state-dependent gate. -/
theorem abs_routed_term_sub_le (w g g' h h' M G D : ℝ)
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hh : |h'| ≤ M)
    (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hd : |h - h'| ≤ D) (hdg : |g - g'| ≤ G * D) :
    |w * g * h - w * g' * h'| ≤ |w| * (1 + M * G) * D := by
  have hsplit : w * g * h - w * g' * h' =
      w * (g * (h - h') + (g - g') * h') := by ring
  have ha : g * |h - h'| ≤ D := calc
    _ ≤ 1 * |h - h'| := mul_le_mul_of_nonneg_right hg₁ (abs_nonneg _)
    _ ≤ D := by simpa using hd
  have hb : |g - g'| * |h'| ≤ G * D * M :=
    mul_le_mul hdg hh (abs_nonneg _) (mul_nonneg hG hD)
  rw [hsplit, abs_mul]
  calc
    |w| * |g * (h - h') + (g - g') * h'|
        ≤ |w| * (g * |h - h'| + |g - g'| * |h'|) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          simpa only [abs_mul, abs_of_nonneg hg] using
            (abs_add_le (g * (h - h')) ((g - g') * h'))
    _ ≤ |w| * (D + G * D * M) := mul_le_mul_of_nonneg_left (add_le_add ha hb) (abs_nonneg _)
    _ = _ := by ring

/-- The row gain uses the sum of absolute signed effective amplitudes. -/
theorem abs_routed_row_sub_le {ι : Type} (edges : Finset ι)
    (w g g' h h' : ι → ℝ) (M G D : ℝ)
    (hg : ∀ e ∈ edges, 0 ≤ g e ∧ g e ≤ 1)
    (hh : ∀ e ∈ edges, |h' e| ≤ M) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hd : ∀ e ∈ edges, |h e - h' e| ≤ D)
    (hdg : ∀ e ∈ edges, |g e - g' e| ≤ G * D) :
    |(∑ e ∈ edges, w e * g e * h e) - (∑ e ∈ edges, w e * g' e * h' e)|
      ≤ (∑ e ∈ edges, |w e|) * (1 + M * G) * D := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ e ∈ edges, (w e * g e * h e - w e * g' e * h' e)|
        ≤ ∑ e ∈ edges, |w e * g e * h e - w e * g' e * h' e| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ edges, |w e| * (1 + M * G) * D := by
      exact Finset.sum_le_sum (fun e he =>
        abs_routed_term_sub_le _ _ _ _ _ M G D (hg e he).1 (hg e he).2
          (hh e he) hD hG (hd e he) (hdg e he))
    _ = _ := by simp only [Finset.sum_mul]

/-- Two-state cell step without an update gate. Bias, external input and a
shared noise sample cancel when comparing pre-activations. -/
theorem continuous_pair_step_bound
    (φ : ℝ → ℝ) (L α ρ β γ b h h' s s' x x' A D : ℝ)
    (hφ : ∀ a c, |φ a - φ c| ≤ L * |a - c|)
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hh : |h - h'| ≤ D) (hs : |s - s'| ≤ D) (hx : |x - x'| ≤ A * D) :
    let nextSlow := ρ * s + β * x
    let nextSlow' := ρ * s' + β * x'
    let slowGain := |ρ| + |β| * A
    let activityGain := L * (|α| + A + |γ| * slowGain)
    max |φ (α * h + x + γ * nextSlow + b) - φ (α * h' + x' + γ * nextSlow' + b)|
        |nextSlow - nextSlow'| ≤ max activityGain slowGain * D := by
  dsimp only
  let t := ρ * s + β * x
  let t' := ρ * s' + β * x'
  let Q := |ρ| + |β| * A
  have hsplit : t - t' = ρ * (s - s') + β * (x - x') := by dsimp [t, t']; ring
  have hslow : |t - t'| ≤ Q * D := by
    rw [hsplit]
    calc
      _ ≤ |ρ * (s - s')| + |β * (x - x')| := abs_add_le _ _
      _ ≤ |ρ| * D + |β| * (A * D) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      _ = Q * D := by dsimp [Q]; ring
  have hpre :
      |α * h + x + γ * t + b - (α * h' + x' + γ * t' + b)|
      ≤ (|α| + A + |γ| * Q) * D := by
    have hr : α * h + x + γ * t + b - (α * h' + x' + γ * t' + b) =
        (α * (h - h') + (x - x')) + γ * (t - t') := by ring
    rw [hr]
    calc
      |(α * (h - h') + (x - x')) + γ * (t - t')|
          ≤ |α * (h - h') + (x - x')| + |γ * (t - t')| :=
        abs_add_le (α * (h - h') + (x - x')) (γ * (t - t'))
      _ ≤ (|α * (h - h')| + |x - x'|) + |γ * (t - t')| :=
        add_le_add (abs_add_le (α * (h - h')) (x - x')) le_rfl
      _ ≤ (|α| * D + A * D) + |γ| * (Q * D) := by
        simp only [abs_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) hx)
          (mul_le_mul_of_nonneg_left hslow (abs_nonneg _))
      _ = _ := by ring
  change max (|φ (α * h + x + γ * t + b) - φ (α * h' + x' + γ * t' + b)|)
    (|t - t'|) ≤ max (L * (|α| + A + |γ| * Q)) Q * D
  have ha : |φ (α * h + x + γ * t + b) - φ (α * h' + x' + γ * t' + b)|
       ≤ (L * (|α| + A + |γ| * Q)) * D := calc
    _ ≤ L * |(α * h + x + γ * t + b) - (α * h' + x' + γ * t' + b)| := hφ _ _
    _ ≤ L * ((|α| + A + |γ| * Q) * D) := mul_le_mul_of_nonneg_left hpre hL
    _ = _ := by ring
  exact max_le
    (ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD))
    (hslow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hD))

/-- Gain of the Tanh two-state cell without an internal update gate, as a
function of a common nonnegative synapse multiplier `scale`. The unscaled
nonnegative row gain is `A`. -/
def scaledContinuousGain (α ρ β γ A scale : ℝ) : ℝ :=
  let routed := A * scale
  let slow := |ρ| + |β| * routed
  max (|α| + routed + |γ| * slow) slow

/-- Bisection may use the gain bound itself, even when the network's observed
response to weight scaling is not monotone. -/
theorem scaledContinuousGain_monotone (α ρ β γ A : ℝ) (hA : 0 ≤ A) :
    Monotone (scaledContinuousGain α ρ β γ A) := by
  intro x y hxy
  have hr := mul_le_mul_of_nonneg_left hxy hA
  have hs : |ρ| + |β| * (A * x) ≤ |ρ| + |β| * (A * y) :=
    add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
  exact max_le_max
    (add_le_add (add_le_add (le_refl _) hr) (mul_le_mul_of_nonneg_left hs (abs_nonneg _))) hs

/-- The same step bound in the weighted norm with slow coordinate `s / r`. -/
theorem continuous_pair_weighted_step_bound
    (φ : ℝ → ℝ) (L α ρ β γ b h h' s s' x x' A D r : ℝ)
    (hφ : ∀ a c, |φ a - φ c| ≤ L * |a - c|)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hr : 0 < r)
    (hh : |h - h'| ≤ D) (hs : |s - s'| / r ≤ D) (hx : |x - x'| ≤ A * D) :
    let t := ρ * s + β * x
    let t' := ρ * s' + β * x'
    let slowGain := |ρ| + |β / r| * A
    let activityGain := L * (|α| + A + |γ * r| * slowGain)
    max |φ (α * h + x + γ * t + b) - φ (α * h' + x' + γ * t' + b)|
        (|t - t'| / r) ≤ max activityGain slowGain * D := by
  have hn : |s / r - s' / r| ≤ D := by
    rwa [← sub_div, abs_div, abs_of_pos hr]
  have ht : ρ * (s / r) + (β / r) * x = (ρ * s + β * x) / r := by ring
  have ht' : ρ * (s' / r) + (β / r) * x' = (ρ * s' + β * x') / r := by ring
  have hc (t : ℝ) : γ * r * (t / r) = γ * t := by
    field_simp [ne_of_gt hr]
  have bound := continuous_pair_step_bound φ L α ρ (β / r) (γ * r) b h h'
    (s / r) (s' / r) x x' A D hφ hL hD hh hn hx
  dsimp only at bound ⊢
  rwa [ht, ht', hc, hc, ← sub_div, abs_div, abs_of_pos hr] at bound

/-- The slow row meets the target exactly when its distance scale is large
enough. The activity row is nondecreasing in that scale. -/
theorem slow_row_le_target_iff (retention drive target scale : ℝ)
    (hscale : 0 < scale) (hm : retention < target) :
    retention + drive / scale ≤ target ↔ drive / (target - retention) ≤ scale := by
  rw [div_le_iff₀ (sub_pos.mpr hm)]
  constructor
  · intro h
    have hp := (div_le_iff₀ hscale).mp (show drive / scale ≤ target - retention by linarith)
    nlinarith
  · intro h
    have hp := (div_le_iff₀ hscale).mpr (show drive ≤ (target - retention) * scale by nlinarith)
    linarith

/-- The slow state stays in an interval if retention and forcing fit its cap. -/
theorem slow_state_invariant (ρ β s x S X : ℝ)
    (hs : |s| ≤ S) (hx : |x| ≤ X) (hcap : |ρ| * S + |β| * X ≤ S) :
    |ρ * s + β * x| ≤ S := by
  calc
    _ ≤ |ρ * s| + |β * x| := abs_add_le _ _
    _ ≤ |ρ| * S + |β| * X := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    _ ≤ _ := hcap

/-- An update gate adds a gain term from its own variation. The remainder
interpolates between the previous activity gain and the candidate gain. -/
theorem gated_activity_sub_le (h h' c c' g g' lo Q G D : ℝ)
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hlo : lo ≤ g)
    (hD : 0 ≤ D) (hh : |h - h'| ≤ D) (hc : |c - c'| ≤ Q * D)
    (hdg : |g - g'| ≤ G * D) (hgap : |c' - h'| ≤ 2) :
    |((1 - g) * h + g * c) - ((1 - g') * h' + g' * c')|
      ≤ (max Q (1 - lo + lo * Q) + 2 * G) * D := by
  have H : ((1 - g) * h + g * c) - ((1 - g') * h' + g' * c') =
      ((1 - g) * (h - h') + g * (c - c')) + (g - g') * (c' - h') := by ring
  have blend : 1 - g + g * Q ≤ max Q (1 - lo + lo * Q) := by
    rcases le_total Q 1 with hq | hq
    · have hmul := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hq)
      exact (show 1 - g + g * Q ≤ 1 - lo + lo * Q by nlinarith).trans (le_max_right _ _)
    · have hmul := mul_nonneg (sub_nonneg.mpr hg₁) (sub_nonneg.mpr hq)
      exact (show 1 - g + g * Q ≤ Q by nlinarith).trans (le_max_left _ _)
  have changeGate : |g - g'| * |c' - h'| ≤ (G * D) * 2 :=
    mul_le_mul hdg hgap (abs_nonneg _) ((abs_nonneg _).trans hdg)
  rw [H]
  calc
    _ ≤ (|(1 - g) * (h - h')| + |g * (c - c')|) + |(g - g') * (c' - h')| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((1 - g) * D + g * (Q * D)) + (G * D) * 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hg₁), abs_of_nonneg hg]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hg₁))
        (mul_le_mul_of_nonneg_left hc hg)) changeGate
    _ = (1 - g + g * Q) * D + (2 * G) * D := by ring
    _ ≤ max Q (1 - lo + lo * Q) * D + (2 * G) * D :=
      add_le_add (mul_le_mul_of_nonneg_right blend hD) le_rfl
    _ = _ := by ring

/-- A bounded candidate and a bounded previous activity keep the update-gated
activity in the same interval for any gate value in `[0,1]`. -/
theorem gated_activity_bound (h c g M : ℝ) (hh : |h| ≤ M) (hc : |c| ≤ M)
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) : |(1 - g) * h + g * c| ≤ M := by
  calc
    _ ≤ |(1 - g) * h| + |g * c| := abs_add_le _ _
    _ ≤ (1 - g) * M + g * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hg₁), abs_of_nonneg hg]
      exact add_le_add (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hg₁))
        (mul_le_mul_of_nonneg_left hc hg)
    _ = M := by ring

end
end NERVA.Token
