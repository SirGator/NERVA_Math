import NERVA.Learning.Homeostasis

namespace NERVA

/-- A quiet cell with insufficient estimated input retains its intrinsic current
    at this update, provided the current already lies within its bounds. -/
theorem quietMotor_current_unchanged (p : HomeostasisParams) {i firingAvg inputAvg dt : ℝ}
    (hquiet : firingAvg ≤ p.targetRate) (hinput : inputAvg < p.targetInput)
    (hmin : p.minIntrinsic ≤ i) (hmax : i ≤ p.maxIntrinsic) :
    maintainIntrinsic p i firingAvg inputAvg dt = i := by
  have he : firingAvg - p.targetRate ≤ 0 := sub_nonpos.mpr hquiet
  have hgate : smoothGateRule p.transitionWidth (firingAvg - p.targetRate) = 0 := by
    unfold smoothGateRule
    split
    · simp [not_lt.mpr he]
    · rename_i hwidth
      have hdiv := div_nonpos_of_nonpos_of_nonneg he (le_of_lt (lt_of_not_ge hwidth))
      simp [smoothGate, max_eq_left (le_trans (min_le_right _ _) hdiv)]
  have hr : intrinsicRate p firingAvg inputAvg = 0 := by
    simp [intrinsicRate, not_le.mpr hinput, intrinsicRateMissingInput, max_eq_left he, hgate]
  simp [maintainIntrinsic, hr, min_eq_right hmax, max_eq_right hmin]

/-- A quiet motor cell with sufficient estimated input and a zero ceiling
    recovers strictly toward zero over a positive maintenance interval. -/
theorem quietMotor_current_recovers (p : HomeostasisParams) {i firingAvg inputAvg dt : ℝ}
    (hquiet : firingAvg < p.targetRate) (hinput : p.targetInput ≤ inputAvg)
    (hk : 0 < p.kIntrinsic) (hdt : 0 < dt) (hi : i < 0)
    (hcap : p.maxIntrinsic = 0) :
    i < maintainIntrinsic p i firingAvg inputAvg dt ∧
      maintainIntrinsic p i firingAvg inputAvg dt ≤ 0 := by
  have hr : 0 < intrinsicRate p firingAvg inputAvg := by
    rw [intrinsicRate, ite_eq_left hinput, intrinsicRateAdequateInput]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hk) (sub_neg.mpr hquiet)
  refine ⟨?_, hcap ▸ (maintainIntrinsic_mem p i firingAvg inputAvg dt).2⟩
  unfold maintainIntrinsic
  apply lt_of_lt_of_le _ (le_max_right _ _)
  rw [lt_min_iff, hcap]
  exact ⟨hi, lt_add_of_pos_right _ (mul_pos hr hdt)⟩

end NERVA
