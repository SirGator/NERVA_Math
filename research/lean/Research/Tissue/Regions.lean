import Research.Tissue.Stability

/-! Groups are sets of cells obtained from an activity measurement. A
separate causal intervention masks their outgoing contributions. -/
namespace Research.Tissue
open Finset
open scoped BigOperators
variable {Cell : Type*} [Fintype Cell] [DecidableEq Cell]

noncomputable def activeGroup (activity : Field Cell) (threshold : ℝ) : Finset Cell := by
  classical
  exact univ.filter fun i => threshold ≤ activity i

omit [DecidableEq Cell] in
theorem activeGroup_membership (activity : Field Cell) (threshold : ℝ) (i : Cell) :
    i ∈ activeGroup activity threshold ↔ threshold ≤ activity i := by
  classical
  simp [activeGroup]

noncomputable def projection (sources : Finset Cell) (w : Coupling Cell) (x : Field Cell) (i : Cell) : ℝ :=
  ∑ j ∈ sources, w i j * x j

theorem response_decomposes (sources : Finset Cell) (w : Coupling Cell) (x : Field Cell) (i : Cell) :
    response w x i = projection sources w x i + projection (univ \ sources) w x i := by
  unfold response projection
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ sources)]

/-- The group is necessary for a particular one-step threshold crossing
exactly when the remaining drive lies below threshold and the joint
drive reaches it. No group identity enters the underlying response. -/
theorem lesion_removes_crossing_iff (sources : Finset Cell) (w : Coupling Cell)
    (x : Field Cell) (i : Cell) (threshold : ℝ) :
    (threshold ≤ response w x i ∧ projection (univ \ sources) w x i < threshold) ↔
    (projection (univ \ sources) w x i < threshold ∧
      threshold ≤ projection sources w x i + projection (univ \ sources) w x i) := by
  rw [response_decomposes sources w x i, and_comm]

/-- Matching group size alone places no bound on the difference in
their one-step contributions, even with identical incoming coefficients. -/
theorem size_matched_counterexample (amplitude : ℝ) (h : 0 < amplitude) :
    ∃ (a b : Finset (Fin 2)) (w : Coupling (Fin 2)) (x : Field (Fin 2)),
      a.card = b.card ∧ projection a w x 0 ≠ projection b w x 0 := by
  refine ⟨{0}, {1}, (fun _ _ => 1), (fun j => if j = 0 then amplitude else 0), ?_⟩
  simp [projection, ne_of_gt h]

end Research.Tissue
