module

public import Research.ActionChoice.History

@[expose] public section

/-! Identification from acknowledged actions in a finite prefix. The response
map is deterministic and fixed within the chosen context. -/
namespace Research.ActionChoice.Exposure

open History (path observed_path)

/-- Agreement on every observed sample is exactly agreement on the actions
that occur in the finite transcript, including repeated actions. -/
theorem visited_agreement_iff {Action Outcome : Type*} (recorded : ℕ → Action)
    (horizon : ℕ) (left right : Action → Outcome) :
    (∀ i < horizon, left (recorded i) = right (recorded i)) ↔
      ∀ action, (∃ i < horizon, recorded i = action) → left action = right action := by
  constructor
  · intro agrees action witness
    obtain ⟨i, inPrefix, rfl⟩ := witness
    exact agrees i inPrefix
  · intro agrees i inPrefix
    exact agrees (recorded i) ⟨i, inPrefix, rfl⟩

/-- Changing just an unvisited action preserves the entire observed motor
trajectory through the horizon, even when later choices depend on earlier
observations. The supplied alternative outcome must actually differ. -/
theorem unvisited_countermodel {State Action Outcome : Type*}
    (choose : State → Action) (learn : State → Action → Outcome → State)
    (world : Action → Outcome) (start : State) (horizon : ℕ)
    {skipped : Action} {different : Outcome} (distinct : different ≠ world skipped)
    (unvisited : ∀ i < horizon, choose (path choose learn (fun _ => world) start i) ≠ skipped) :
    ∃ alternative : Action → Outcome,
      alternative skipped ≠ world skipped ∧
      (∀ a, a ≠ skipped → alternative a = world a) ∧
      (∀ i ≤ horizon, path choose learn (fun _ => world) start i =
        path choose learn (fun _ => alternative) start i) := by
  classical
  let alternative := Function.update world skipped different
  have same (a : Action) (away : a ≠ skipped) : alternative a = world a :=
    Function.update_of_ne away different world
  refine ⟨alternative, by simpa [alternative] using distinct, same, ?_⟩
  intro i inPrefix
  apply observed_path
  intro j before
  exact (same _ (unvisited j (before.trans_le inPrefix))).symm

end Research.ActionChoice.Exposure
