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

end NERVA.Token
