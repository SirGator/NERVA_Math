import NERVA.Learning.Homeostasis

/-! Conditional input attenuation in the GUI assay. These bounds use NERVA's
real-valued maintenance rule. The input estimate has to be checked at each
maintenance event. Low image brightness alone does not establish this premise. -/

namespace Research.GuiHomeostasis
open NERVA

/-- In the missing-input branch the intrinsic current cannot recover,
even at a low firing rate. The structural drive has its own update. -/
theorem missing_input_nonincreasing (p : HomeostasisParams) {i firing input dt : ℝ}
    (valid : p.minIntrinsic ≤ i) (gain : 0 ≤ p.kIntrinsic)
    (sparse : input < p.targetInput) (time : 0 ≤ dt) :
    maintainIntrinsic p i firing input dt ≤ i := by
  have gate : 0 ≤ smoothGateRule p.transitionWidth (firing - p.targetRate) := by
    unfold smoothGateRule
    split
    · split <;> norm_num
    · exact le_max_left _ _
  have rate : intrinsicRate p firing input ≤ 0 := by
    rw [intrinsicRate, ite_eq_right (not_le.mpr sparse)]
    exact mul_nonpos_of_nonneg_of_nonpos gain (neg_nonpos.mpr
      (add_nonneg (le_max_left _ _) (mul_nonneg (sub_nonneg.mpr sparse.le) gate)))
  exact max_le valid ((min_le_right _ _).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg rate time)))

/-- The bound extends to any number of samples, allowing different firing
rates, inputs and elapsed times at every maintenance event. -/
theorem missing_input_run (p : HomeostasisParams) (current firing input dt : ℕ → ℝ)
    (valid : p.minIntrinsic ≤ current 0) (gain : 0 ≤ p.kIntrinsic)
    (step : ∀ n, current (n + 1) = maintainIntrinsic p (current n) (firing n) (input n) (dt n))
    (sparse : ∀ n, input n < p.targetInput) (time : ∀ n, 0 ≤ dt n) :
    Antitone current := by
  apply antitone_nat_of_succ_le
  intro n
  have floor : p.minIntrinsic ≤ current n := by
    cases n with
    | zero => exact valid
    | succ k =>
      rw [step]
      exact (maintainIntrinsic_mem _ _ _ _ _).1
  rw [step]
  exact missing_input_nonincreasing p floor gain (sparse n) (time n)

end Research.GuiHomeostasis
