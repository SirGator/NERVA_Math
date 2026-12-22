module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Conditional voltage and threshold bounds for a fixed arrival schedule.
The coefficient of each contact already includes the release and decay of
all its arrivals before the decision. Refractory eligibility, arrival times,
coefficients and non-synaptic voltage terms are shared between the two runs. -/

public section

namespace Research.ActionChoice.MotorWeightMargin

open scoped BigOperators

theorem retained_weight_error_le {ι : Type} (contacts : Finset ι)
    (gain before after : ι → ℝ) :
    |(∑ i ∈ contacts, gain i * after i) - (∑ i ∈ contacts, gain i * before i)| ≤
      ∑ i ∈ contacts, |gain i| * |after i - before i| := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ contacts, |gain i * after i - gain i * before i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_sub, abs_mul]

/-- A strictly positive gap between the error budget and the distance to
threshold preserves both branches of a single eligible threshold decision. -/
theorem threshold_preserved {reference alternate threshold budget : ℝ}
    (error : |alternate - reference| ≤ budget)
    (margin : budget < |reference - threshold|) :
    (threshold ≤ reference) ↔ (threshold ≤ alternate) := by
  have drift := abs_lt.mp (error.trans_lt margin)
  by_cases fires : threshold ≤ reference
  · rw [abs_of_nonneg (sub_nonneg.mpr fires)] at drift
    exact ⟨fun _ => by linarith [drift.1], fun _ => fires⟩
  · have below : reference < threshold := lt_of_not_ge fires
    rw [abs_of_neg (sub_neg.mpr below)] at drift
    exact ⟨fun h => False.elim (fires h), fun h => by linarith [drift.2]⟩

/-- Sufficient test for unchanged output at the next eligible decision batch
when the only change is the set of contact weights. -/
theorem retained_weight_threshold_preserved {ι : Type} (contacts : Finset ι)
    (gain before after : ι → ℝ) (base threshold : ℝ)
    (margin : (∑ i ∈ contacts, |gain i| * |after i - before i|) <
      |base + (∑ i ∈ contacts, gain i * before i) - threshold|) :
    threshold ≤ base + (∑ i ∈ contacts, gain i * before i) ↔
      threshold ≤ base + (∑ i ∈ contacts, gain i * after i) := by
  apply threshold_preserved _ margin
  rw [add_sub_add_left_eq_sub]
  exact retained_weight_error_le contacts gain before after

end Research.ActionChoice.MotorWeightMargin
