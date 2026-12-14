import Research.Tissue.Stability

/-! Proportional competition at the receiving cell. New contacts and
current weight edits belong to the same proposed row before projection. -/
namespace Research.Tissue
open scoped BigOperators
variable {Cell : Type*} [Fintype Cell]

noncomputable def rowTotal (x : Field Cell) : ℝ := ∑ j, x j

noncomputable def project (budget : ℝ) (x : Field Cell) : Field Cell :=
  fun j => if budget < rowTotal x then x j * (budget / rowTotal x) else x j

theorem project_under_budget {x : Field Cell} {budget : ℝ}
    (hBudget : 0 ≤ budget) : rowTotal (project budget x) ≤ budget := by
  by_cases h : budget < rowTotal x
  · have hTotal : rowTotal x ≠ 0 := ne_of_gt (hBudget.trans_lt h)
    have hEq : rowTotal (project budget x) = budget := by
      change (∑ j, project budget x j) = budget
      simp only [project, h, ite_true, ← Finset.sum_mul]
      change rowTotal x * (budget / rowTotal x) = budget
      field_simp
    exact hEq.le
  · change (∑ j, project budget x j) ≤ budget
    simp only [project, h, ite_false]
    exact le_of_not_gt h

theorem project_nonnegative {x : Field Cell} {budget : ℝ}
    (hBudget : 0 ≤ budget) (hX : ∀ j, 0 ≤ x j) (j : Cell) :
    0 ≤ project budget x j := by
  by_cases h : budget < rowTotal x
  · simp only [project, h, ite_true]
    exact mul_nonneg (hX j) (div_nonneg hBudget (hBudget.trans h.le))
  · simpa [project, h] using hX j

theorem projection_preserves_relative_priority {x : Field Cell} (j k : Cell)
    {budget : ℝ} (hBudget : 0 < budget) :
    project budget x j < project budget x k ↔ x j < x k := by
  by_cases h : budget < rowTotal x
  · simp only [project, h, ite_true]
    constructor
    · intro hOrder
      exact lt_of_mul_lt_mul_right hOrder (div_pos hBudget (hBudget.trans h)).le
    · intro hOrder
      exact mul_lt_mul_of_pos_right hOrder (div_pos hBudget (hBudget.trans h))
  · simp [project, h]

theorem projected_coupling_bound (w : Coupling Cell) {budget : ℝ}
    (hBudget : 0 ≤ budget) (hW : ∀ i j, 0 ≤ w i j) :
    RowBound (fun i => project budget (w i)) budget := by
  intro i
  simp_rw [abs_of_nonneg (project_nonnegative hBudget (hW i) _)]
  exact project_under_budget hBudget

/-- Changing the graph and the proposals between windows preserves the
envelope when each resulting row is projected to the same local bound. -/
theorem projected_switching_decay {w : ℕ → Coupling Cell} {budget bound : ℝ}
    {initial : Field Cell} (hBudget : 0 ≤ budget) (hBound : 0 ≤ bound)
    (hW : ∀ n i j, 0 ≤ w n i j) (hX : ActivityBound initial bound) (n : ℕ) :
    ActivityBound (unforced (fun t i => project budget (w t i)) initial n) (budget ^ n * bound) :=
  switched_decay hBudget hBound (fun t => projected_coupling_bound (w t) hBudget (hW t)) hX n

end Research.Tissue
