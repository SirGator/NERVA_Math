import Research.Tissue.Regions

/-! Exact retention when the consumed weights are protected, and a
capacity obstruction in a two-demand shared resource. -/
namespace Research.Tissue
open Finset
open scoped BigOperators
variable {Cell : Type*}

theorem protected_projection_retained {sources : Finset Cell} {before after : Coupling Cell}
    {x : Field Cell} {target : Cell}
    (hProtected : ∀ j ∈ sources, after target j = before target j) :
    projection sources after x target = projection sources before x target := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [hProtected j hj]

/-- Exact feasibility in the scalar model of two coexisting minimum
allocations from one row budget. An allocation above the cap cannot be
made possible by changing the order of its acquisition. -/
theorem simultaneous_demands_iff {old new budget : ℝ}
    (hOld : 0 ≤ old) (hNew : 0 ≤ new) :
    (∃ o n : ℝ, 0 ≤ o ∧ 0 ≤ n ∧ old ≤ o ∧ new ≤ n ∧ o + n ≤ budget) ↔
    old + new ≤ budget := by
  constructor
  · rintro ⟨_, _, _, _, ho, hn, hb⟩
    exact (add_le_add ho hn).trans hb
  · intro h
    exact ⟨old, new, hOld, hNew, le_rfl, le_rfl, h⟩

theorem capacity_obstruction_example :
    ¬ ∃ old new : ℝ, (0.6 : ℝ) ≤ old ∧ (0.6 : ℝ) ≤ new ∧ old + new ≤ 1 := by
  rintro ⟨_, _, ho, hn, hb⟩
  linarith

end Research.Tissue
