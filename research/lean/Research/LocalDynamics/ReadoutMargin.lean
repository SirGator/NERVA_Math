module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.ReadoutMargin

/-- The midpoint of the highest negative and lowest positive scores. -/
noncomputable def midpoint (negativeUpper positiveLower : ℝ) : ℝ :=
  (negativeUpper + positiveLower) / 2

/-- The distance provided on both sides of a candidate threshold.
If the classes overlap, the quantity may be nonpositive. -/
noncomputable def commonMargin (negativeUpper positiveLower threshold : ℝ) : ℝ :=
  min (threshold - negativeUpper) (positiveLower - threshold)

theorem midpoint_gaps (negativeUpper positiveLower : ℝ) :
    midpoint negativeUpper positiveLower - negativeUpper = (positiveLower - negativeUpper) / 2 ∧
    positiveLower - midpoint negativeUpper positiveLower = (positiveLower - negativeUpper) / 2 := by
  constructor <;> unfold midpoint <;> ring

theorem midpoint_common_margin (negativeUpper positiveLower : ℝ) :
    commonMargin negativeUpper positiveLower (midpoint negativeUpper positiveLower) =
      (positiveLower - negativeUpper) / 2 := by
  obtain ⟨hl, hr⟩ := midpoint_gaps negativeUpper positiveLower
  simp [commonMargin, hl, hr]

/-- Every threshold has at least one gap no larger than half the class gap. -/
theorem midpoint_optimal (negativeUpper positiveLower threshold : ℝ) :
    commonMargin negativeUpper positiveLower threshold ≤
      commonMargin negativeUpper positiveLower (midpoint negativeUpper positiveLower) := by
  rw [midpoint_common_margin]
  have hl := min_le_left (threshold - negativeUpper) (positiveLower - threshold)
  have hr := min_le_right (threshold - negativeUpper) (positiveLower - threshold)
  unfold commonMargin
  linarith only [hl, hr]

theorem midpoint_unique (negativeUpper positiveLower threshold : ℝ)
    (h : commonMargin negativeUpper positiveLower threshold =
      commonMargin negativeUpper positiveLower (midpoint negativeUpper positiveLower)) :
    threshold = midpoint negativeUpper positiveLower := by
  rw [midpoint_common_margin] at h
  have hl : commonMargin negativeUpper positiveLower threshold ≤ threshold - negativeUpper :=
    min_le_left _ _
  have hr : commonMargin negativeUpper positiveLower threshold ≤ positiveLower - threshold :=
    min_le_right _ _
  unfold midpoint
  linarith only [h, hl, hr]

/-- A perturbation below the common margin preserves both threshold decisions. -/
theorem separates_under_perturbation
    {negative positive negativeUpper positiveLower threshold epsilon deltaNegative deltaPositive : ℝ}
    (hn : negative ≤ negativeUpper) (hp : positiveLower ≤ positive)
    (hdn : |deltaNegative| ≤ epsilon) (hdp : |deltaPositive| ≤ epsilon)
    (hmargin : epsilon < commonMargin negativeUpper positiveLower threshold) :
    negative + deltaNegative < threshold ∧ threshold < positive + deltaPositive := by
  have hl := hmargin.trans_le (min_le_left (threshold - negativeUpper) (positiveLower - threshold))
  have hr := hmargin.trans_le (min_le_right (threshold - negativeUpper) (positiveLower - threshold))
  exact ⟨by linarith only [hn, hl, (abs_le.mp hdn).2],
    by linarith only [hp, hr, (abs_le.mp hdp).1]⟩

theorem midpoint_robust
    {negative positive negativeUpper positiveLower epsilon deltaNegative deltaPositive : ℝ}
    (hn : negative ≤ negativeUpper) (hp : positiveLower ≤ positive)
    (hdn : |deltaNegative| ≤ epsilon) (hdp : |deltaPositive| ≤ epsilon)
    (hmargin : epsilon < (positiveLower - negativeUpper) / 2) :
    negative + deltaNegative < midpoint negativeUpper positiveLower ∧
      midpoint negativeUpper positiveLower < positive + deltaPositive := by
  apply separates_under_perturbation hn hp hdn hdp
  rwa [midpoint_common_margin]

end Research.LocalDynamics.ReadoutMargin
