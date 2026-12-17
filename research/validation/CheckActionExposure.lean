import Research.ActionChoice.Exposure

open Research.ActionChoice.Exposure
open Research.ActionChoice.History (path)

private def choose (previous : Bool) : Fin 3 := if previous then 1 else 0
private def learn (_ : Bool) (_ : Fin 3) (effect : Bool) : Bool := effect
private def world (action : Fin 3) : Bool := decide (action = 0)

-- The policy changes its next choice with the previous outcome. Two
-- plausible physical worlds still disagree at third, untried port.
example (n : ℕ) :
    ∃ alternative : Fin 3 → Bool, alternative 2 ≠ world 2 ∧
      (∀ a, a ≠ 2 → alternative a = world a) ∧
      (∀ i ≤ n, path choose learn (fun _ => world) false i =
        path choose learn (fun _ => alternative) false i) := by
  apply unvisited_countermodel choose learn world false n (different := true) (by decide)
  intro i _
  unfold choose
  split <;> decide

private def sampled (i : ℕ) : Fin 3 := if i = 0 then 0 else if i = 1 then 1 else 2

example {left right : Fin 3 → Bool} (observations : ∀ i < 3, left (sampled i) = right (sampled i)) :
    left = right := by
  funext a
  apply (visited_agreement_iff sampled 3 left right).mp observations
  exact ⟨a.val, a.isLt, by fin_cases a <;> rfl⟩
