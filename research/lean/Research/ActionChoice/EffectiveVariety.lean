module

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
import Mathlib.Tactic

@[expose] public section

/-!
# Effective variety of observed actions

The input contains the counts of completed actions by label. The index set
may contain zeros. The upper bound counts only labels with positive counts.
-/

namespace Research.ActionChoice

variable {Label : Type*} (labels : Finset Label) (count : Label → ℕ)

/-- Reciprocal of the same-label probability under two independent draws
from the empirical distribution. An empty observation window has value zero. -/
noncomputable def effectiveVariety : ℝ :=
  (∑ label ∈ labels, (count label : ℝ)) ^ 2 /
    ∑ label ∈ labels, (count label : ℝ) ^ 2

theorem effectiveVariety_at_least_one
    (observed : ∃ label ∈ labels, 0 < count label) :
    1 ≤ effectiveVariety labels count := by
  obtain ⟨label, member, positive⟩ := observed
  have squareMass : 0 < ∑ i ∈ labels, (count i : ℝ) ^ 2 := by
    refine lt_of_lt_of_le (sq_pos_of_pos (Nat.cast_pos.mpr positive))
      (Finset.single_le_sum (fun i _ => sq_nonneg (count i : ℝ)) member)
  unfold effectiveVariety
  apply (le_div_iff₀ squareMass).mpr
  rw [one_mul]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem effectiveVariety_le_observed :
    effectiveVariety labels count ≤ ((labels.filter (fun label => 0 < count label)).card : ℝ) := by
  classical
  let observed := labels.filter (fun label => 0 < count label)
  have total : (∑ i ∈ observed, (count i : ℝ)) = ∑ i ∈ labels, (count i : ℝ) := by
    apply Finset.sum_filter_of_ne
    intro i _ nonzero
    exact Nat.pos_of_ne_zero (by exact_mod_cast nonzero)
  have squares : (∑ i ∈ observed, (count i : ℝ) ^ 2) =
      ∑ i ∈ labels, (count i : ℝ) ^ 2 := by
    apply Finset.sum_filter_of_ne
    intro i _ nonzero
    by_contra absent
    simp [Nat.eq_zero_of_not_pos absent] at nonzero
  unfold effectiveVariety
  rw [← total, ← squares]
  by_cases positive : 0 < ∑ i ∈ observed, (count i : ℝ) ^ 2
  · exact (div_le_iff₀ positive).mpr
      (sq_sum_le_card_mul_sum_sq (s := observed) (f := fun i => (count i : ℝ)))
  · have zero : ∑ i ∈ observed, (count i : ℝ) ^ 2 = 0 :=
      le_antisymm (le_of_not_gt positive) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [zero, div_zero]
    exact Nat.cast_nonneg _

/-- Repeating the entire observation window uniformly leaves the measure unchanged. -/
theorem effectiveVariety_scale (factor : ℕ) (positive : 0 < factor) :
    effectiveVariety labels (fun i => factor * count i) = effectiveVariety labels count := by
  have squareFactor : (factor : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (Nat.cast_pos.mpr positive))
  unfold effectiveVariety
  push_cast
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, mul_div_mul_left _ _ squareFactor]

example : effectiveVariety ({true, false} : Finset Bool) (fun _ : Bool => 2) = 2 := by
  norm_num [effectiveVariety]

example : effectiveVariety ({true, false} : Finset Bool) (fun label : Bool => if label then 85 else 0) = 1 := by
  norm_num [effectiveVariety]

end Research.ActionChoice
