module

public import NERVA.Dynamics.CellUpdate
public import Mathlib.Tactic.NormNum

/-!
# Sensitivity of an active gated cell to incoming current

The gap from the observed output to either activity boundary controls
both paths from the current, through the candidate and through the gate.
No assumption on the sign of the stimulus or the old activity is used.
-/

@[expose] public section
namespace NERVA.Dynamics.CellUpdate
open Real
noncomputable section

/-- Differentiate the observation while holding the old activity fixed. -/
theorem current_deriv (r a c m b x z : ℝ) :
    let u := fraction r a c z x
    let v := candidate m b z x
    HasDerivAt (fun w => step r a c m b w x)
      (u*(1-v^2) + (v-x)*u*(1-u)*a) z := by
  have h := pullback (hasDerivAt_const z r) (hasDerivAt_const z a)
    (hasDerivAt_const z c) (hasDerivAt_const z m) (hasDerivAt_const z b)
    (hasDerivAt_id' z) (hasDerivAt_const z x) 1
  simpa only [one_mul, mul_one, mul_zero, add_zero, zero_add] using h

private theorem upper_gap {x v u : ℝ} (hx : x ≤ 1) (hv : v ≤ 1)
    (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    u*(1-v^2) ≤ 2*(1-((1-u)*x + u*v)) ∧
    |(v-x)*u*(1-u)| ≤ 1-((1-u)*x + u*v) := by
  have ux := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx)
  have uv := mul_nonneg h0 (sub_nonneg.mpr hv)
  constructor
  · linarith [mul_nonneg h0 (sq_nonneg (1-v))]
  · have t := mul_nonneg h0 (sub_nonneg.mpr h1)
    apply abs_le.mpr
    constructor
    · linarith [mul_nonneg t (sub_nonneg.mpr hx), mul_nonneg h0 uv]
    · linarith [mul_nonneg t (sub_nonneg.mpr hv), mul_nonneg (sub_nonneg.mpr h1) ux]

/-- At either boundary the old activity can be arbitrarily far from the
candidate. The same convex combination limits the sensitivity of the gate. -/
theorem saturation_parts {x v u : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1)
    (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    u*(1-v^2) ≤ 2*(1-|((1-u)*x + u*v)|) ∧
    |(v-x)*u*(1-u)| ≤ 1-|((1-u)*x + u*v)| := by
  rcases le_total 0 ((1-u)*x + u*v) with h | h
  · rw [abs_of_nonneg h]
    exact upper_gap (abs_le.mp hx).2 (abs_le.mp hv).2 h0 h1
  · rw [abs_of_nonpos h]
    have p := upper_gap (neg_le.mpr (abs_le.mp hx).1) (neg_le.mpr (abs_le.mp hv).1) h0 h1
    rw [neg_sq, show -v - -x = -(v-x) by ring, neg_mul, neg_mul, abs_neg,
        show (1-u)* -x + u * -v = -((1-u)*x + u*v) by ring] at p
    exact p

/-- A local derivative, not a bound on complete recurrent trajectories. -/
theorem current_sensitivity (r a c m b z : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    |deriv (fun w => step r a c m b w x) z| ≤
      (2+|a|)*(1-|step r a c m b z x|) := by
  rw [(current_deriv r a c m b x z).deriv]
  let u := fraction r a c z x
  let v := candidate m b z x
  have h0 : 0 ≤ u := sigmoid_nonneg _
  have h1 : u ≤ 1 := sigmoid_le_one _
  have hv : |v| ≤ 1 := (abs_tanh_lt_one _).le
  obtain ⟨hp, hq⟩ := saturation_parts hx hv h0 h1
  have hc : 0 ≤ u*(1-v^2) := mul_nonneg h0 (sub_nonneg.mpr (tanh_sq_lt_one _).le)
  change |u*(1-v^2) + (v-x)*u*(1-u)*a| ≤ (2+|a|)*(1-|((1-u)*x + u*v)|)
  refine le_trans (abs_add_le ..) ?_
  rw [abs_of_nonneg hc, abs_mul]
  linarith [mul_le_mul_of_nonneg_right hq (abs_nonneg a)]

end
end NERVA.Dynamics.CellUpdate
