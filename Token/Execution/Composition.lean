import Token.Execution.Termination

namespace NERVA.Token

/-- A conditional composition charges one step for selecting a branch. -/
def branchRun {S : Type} (select : S → Bool) (onTrue onFalse : S → Run S) (input : S) :
    Run S :=
  let chosen := if select input then onTrue input else onFalse input
  ⟨chosen.state, chosen.steps + 1⟩

/-- The selected branch determines the resulting state. -/
theorem branchRun_state {S : Type} (select : S → Bool) (onTrue onFalse : S → Run S)
    (input : S) :
    (branchRun select onTrue onFalse input).state =
      if select input then (onTrue input).state else (onFalse input).state := by
  by_cases h : select input = true <;> simp [branchRun, h]

/-- Independently of the decision, one plus the larger branch bound suffices. -/
theorem branchRun_steps_le {S : Type} (select : S → Bool) (onTrue onFalse : S → Run S)
    (input : S) (trueBound falseBound : ℕ)
    (ht : (onTrue input).steps ≤ trueBound) (hf : (onFalse input).steps ≤ falseBound) :
    (branchRun select onTrue onFalse input).steps ≤ max trueBound falseBound + 1 := by
  by_cases h : select input = true
  · simpa [branchRun, h] using Nat.succ_le_succ (ht.trans (Nat.le_max_left trueBound falseBound))
  · simpa [branchRun, h] using Nat.succ_le_succ (hf.trans (Nat.le_max_right trueBound falseBound))

/-- Fork every branch from the same input, then join in list order. -/
def forkJoinRun {S : Type} (branches : List (S → Run S)) (join : List S → S)
    (input : S) : Run S :=
  let runs := branches.map (fun branch => branch input)
  ⟨join (runs.map Run.state), (runs.map Run.steps).sum + 1⟩

/-- A fork/join charges the sum of branch budgets and one call for the join. -/
theorem forkJoinRun_steps_le {S : Type} (branches : List (S → Run S)) (join : List S → S)
    (input : S) (bound : (S → Run S) → ℕ)
    (h : ∀ branch ∈ branches, (branch input).steps ≤ bound branch) :
    (forkJoinRun branches join input).steps ≤ (branches.map bound).sum + 1 := by
  have sum_le : ((branches.map (fun branch => branch input)).map Run.steps).sum ≤
      (branches.map bound).sum := by
    induction branches with
    | nil => simp
    | cons branch rest ih =>
      have first := h branch (by simp)
      have tail := ih (fun f hf => h f (by simp [hf]))
      simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add first tail
  exact Nat.succ_le_succ sum_le

end NERVA.Token
