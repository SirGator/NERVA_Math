import Mathlib

/-!
Bounds for sign-dependent scaling of local learning proposals.
The statements concern one held proposal and exact real arithmetic.
They do not give convergence of a recurrent network or identify its optimal gains.
-/
namespace Research.PlasticityScale

noncomputable def scaled (ltp ltd delta : ℝ) : ℝ :=
  if delta < 0 then ltd * delta else ltp * delta

theorem compose_bounded {s n r : ℝ}
    (hs : 0 ≤ s ∧ s ≤ 1) (hn : 0 ≤ n ∧ n ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) :
    0 ≤ s * n * r ∧ s * n * r ≤ 1 := by
  refine ⟨mul_nonneg (mul_nonneg hs.1 hn.1) hr.1, ?_⟩
  calc
    s * n * r ≤ 1 * n * r := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 hn.1) hr.1
    _ ≤ 1 := by simpa using mul_le_mul hn.2 hr.2 hr.1 zero_le_one

/-- Scaling preserves the sign and cannot increase the proposed magnitude. -/
theorem scaled_between {ltp ltd delta : ℝ}
    (hp : 0 ≤ ltp ∧ ltp ≤ 1) (hm : 0 ≤ ltd ∧ ltd ≤ 1) :
    min 0 delta ≤ scaled ltp ltd delta ∧ scaled ltp ltd delta ≤ max 0 delta := by
  by_cases h : delta < 0
  · have step : delta ≤ ltd * delta ∧ ltd * delta ≤ 0 :=
      ⟨by simpa using mul_le_mul_of_nonpos_right hm.2 h.le,
        mul_nonpos_of_nonneg_of_nonpos hm.1 h.le⟩
    simpa [scaled, h, min_eq_right h.le, max_eq_left h.le] using step
  · have hn := le_of_not_gt h
    have step : 0 ≤ ltp * delta ∧ ltp * delta ≤ delta :=
      ⟨mul_nonneg hp.1 hn, by simpa using mul_le_mul_of_nonneg_right hp.2 hn⟩
    simpa [scaled, h, min_eq_left hn, max_eq_right hn] using step

/-- For a fixed depressive proposal, decreasing LTD can only retain weight
in the ideal bounded update. The lower and upper caps may erase the difference. -/
theorem reduce_depression {ltp weak strong delta w lo hi : ℝ}
    (h : delta < 0) (order : weak ≤ strong) :
    max lo (min hi (w + scaled ltp strong delta)) ≤
      max lo (min hi (w + scaled ltp weak delta)) := by
  have step : w + strong * delta ≤ w + weak * delta := by
    linarith only [mul_le_mul_of_nonpos_right order h.le]
  simpa [scaled, h] using max_le_max_left lo (min_le_min_left hi step)

end Research.PlasticityScale
