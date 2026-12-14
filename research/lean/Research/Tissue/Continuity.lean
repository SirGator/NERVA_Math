import Mathlib

/-! Observational continuity of a deterministic learner across a checkpoint.
The saved state includes any pending sensor and effector messages that
the continuation can use. -/
namespace Research.Tissue

variable {State Input Checkpoint Output : Type*}

def observeContinuation (step : State → Input → State) (readout : State → Output)
    (initial : State) (input : List Input) : List Output :=
  (input.scanl step initial).map readout

/-- Faithful restoration equates the whole suffix trace and terminal state
with the uninterrupted scan, including the observation at the seam. -/
theorem faithful_checkpoint (step : State → Input → State) (readout : State → Output)
    (save : State → Checkpoint) (load : Checkpoint → State)
    (initial : State) (earlier later : List Input)
    (restored : load (save (earlier.foldl step initial)) = earlier.foldl step initial) :
    observeContinuation step readout (load (save (earlier.foldl step initial))) later =
        observeContinuation step readout (earlier.foldl step initial) later ∧
      later.foldl step (load (save (earlier.foldl step initial))) =
        (earlier ++ later).foldl step initial := by
  rw [restored, List.foldl_append]
  exact ⟨rfl, rfl⟩

/-- Omitting a state component is valid only if any two states collapsed
by the encoder have the same continuation for the input being tested. -/
theorem checkpoint_collision (step : State → Input → State) (readout : State → Output)
    (save : State → Checkpoint) (load : Checkpoint → State) (suffix : List Input)
    {a b : State} (collision : save a = save b)
    (different : observeContinuation step readout a suffix ≠ observeContinuation step readout b suffix) :
    ¬ (observeContinuation step readout (load (save a)) suffix = observeContinuation step readout a suffix ∧
       observeContinuation step readout (load (save b)) suffix = observeContinuation step readout b suffix) := by
  intro ⟨left, right⟩
  apply different
  rw [← left, ← right, collision]

def dispatch (state : Bool × Bool) (_ : Unit) : Bool × Bool := (state.2, false)

/-- Two identical cell bits can yield different continuations when a
pending effector bit is discarded by serialization. -/
theorem dropped_pending_obstructs_restore (load : Bool → Bool × Bool) :
    ¬ ∀ state : Bool × Bool,
      observeContinuation dispatch Prod.fst (load state.1) [()] =
        observeContinuation dispatch Prod.fst state [()] := by
  intro preserved
  have different : observeContinuation dispatch Prod.fst (false, false) [()] ≠
      observeContinuation dispatch Prod.fst (false, true) [()] := by decide
  exact checkpoint_collision dispatch Prod.fst Prod.fst load [()]
    (a := (false, false)) (b := (false, true)) rfl different
    ⟨preserved (false, false), preserved (false, true)⟩

end Research.Tissue
