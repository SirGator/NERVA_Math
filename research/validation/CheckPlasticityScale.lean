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

def blend (rate before target : ℝ) : ℝ :=
  before + rate * (target - before)

theorem blend_bounded {rate before target lo hi : ℝ}
    (hr : 0 ≤ rate ∧ rate ≤ 1) (hb : lo ≤ before ∧ before ≤ hi)
    (ht : lo ≤ target ∧ target ≤ hi) :
    lo ≤ blend rate before target ∧ blend rate before target ≤ hi := by
  have rest : 0 ≤ 1 - rate := sub_nonneg.mpr hr.2
  have lower := add_le_add (mul_le_mul_of_nonneg_left hb.1 rest)
    (mul_le_mul_of_nonneg_left ht.1 hr.1)
  have upper := add_le_add (mul_le_mul_of_nonneg_left hb.2 rest)
    (mul_le_mul_of_nonneg_left ht.2 hr.1)
  unfold blend
  exact ⟨by linarith only [lower], by linarith only [upper]⟩

/-- Under a constant local proposal, the mean and gain approach the proposal
and the configured floor in a weighted error. The bound is per proposal.
It concerns the exact recurrence, before floating-point rounding. -/
theorem constant_proposal_contraction (rate mean signal gain lo hi : ℝ)
    (hr : 0 < rate ∧ rate ≤ 1) (hg : lo ≤ gain) :
    (blend rate gain (lo + (hi - lo) * |mean - signal|) - lo) +
        2 * (hi - lo) * |blend rate mean signal - signal| ≤
      (1 - rate / 2) * ((gain - lo) + 2 * (hi - lo) * |mean - signal|) := by
  have mean_error : |blend rate mean signal - signal| =
      (1 - rate) * |mean - signal| := by
    rw [show blend rate mean signal - signal = (1 - rate) * (mean - signal) by
        unfold blend
        ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2)]
  rw [mean_error]
  have hgain := mul_le_mul_of_nonneg_right (show 1 - rate ≤ 1 - rate / 2 by
    linarith only [hr.1]) (sub_nonneg.mpr hg)
  unfold blend
  linarith only [hgain]

end Research.PlasticityScale
