/-!
# Deferred vocabulary projection in greedy generation

A fixed prompt token advances the model state without consulting the
vocabulary scores. This model assumes a deterministic state transition,
a pure vocabulary projection, and a deterministic greedy selector.
The state can include cached context and random stream state.
-/

namespace Token.Complexity.GenerationProjection

variable {State Symbol Scores : Type}

def eagerGenerate (step : State → Symbol → State) (project : State → Scores)
    (choose : Scores → Symbol) : Nat → State → Scores → List Symbol
  | 0, _, _ => []
  | n + 1, state, scores =>
    let symbol := choose scores
    let next := step state symbol
    symbol :: eagerGenerate step project choose n next (project next)

def generate (step : State → Symbol → State) (project : State → Scores)
    (choose : Scores → Symbol) : Nat → State → List Symbol
  | 0, _ => []
  | n + 1, state =>
    let symbol := choose (project state)
    symbol :: generate step project choose n (step state symbol)

theorem eagerGenerate_eq_generate (step : State → Symbol → State)
    (project : State → Scores) (choose : Scores → Symbol) (count : Nat) (state : State) :
    eagerGenerate step project choose count state (project state) =
      generate step project choose count state := by
  induction count generalizing state with
  | zero => rfl
  | succ n ih =>
    simp [eagerGenerate, generate, ih]

def eagerPrefill (step : State → Symbol → State) (project : State → Scores)
    (choose : Scores → Symbol) (count : Nat) : List Symbol → State → Scores → List Symbol
  | [], state, scores => eagerGenerate step project choose count state scores
  | symbol :: rest, state, _ =>
    let next := step state symbol
    eagerPrefill step project choose count rest next (project next)

theorem eagerPrefill_eq_fold (step : State → Symbol → State)
    (project : State → Scores) (choose : Scores → Symbol) (count : Nat)
    (prompt : List Symbol) (state : State) :
    eagerPrefill step project choose count prompt state (project state) =
      generate step project choose count (prompt.foldl step state) := by
  induction prompt generalizing state with
  | nil => exact eagerGenerate_eq_generate step project choose count state
  | cons symbol rest ih =>
    simpa [eagerPrefill, List.foldl] using ih (step state symbol)

/-- The eager implementation projected once per shared-prefix batch
and once after every suffix or emitted token. -/
def eagerCount (batches suffixTokens requests generated : Nat) : Nat :=
  batches + suffixTokens + requests * generated

def deferredCount (requests generated : Nat) : Nat :=
  requests * generated

theorem saved_projections (batches suffixTokens requests generated : Nat) :
    eagerCount batches suffixTokens requests generated - deferredCount requests generated =
      batches + suffixTokens := by
  simp [eagerCount, deferredCount]

example : eagerCount 1 (16 * 11) 16 32 = 689 := by decide
example : eagerCount 16 (16 * 11) 16 32 = 704 := by decide
example : deferredCount 16 32 = 512 := by decide

end Token.Complexity.GenerationProjection
