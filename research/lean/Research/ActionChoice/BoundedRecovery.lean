module

public import Mathlib

@[expose] public section

/-! The two-key actuator policy used by the independent Sensory VM trials.
The observation flag comes from the native feedback receipt. -/
namespace Research.ActionChoice.BoundedRecovery

inductive Key where
  | a
  | b
  deriving DecidableEq, Repr

def Key.other : Key → Key
  | .a => .b
  | .b => .a

structure State where
  effective : Option Key
  misses : ℕ
  deriving DecidableEq, Repr

def initial : State := ⟨none, 0⟩

/-- An absent motor is a wait. Returning a different key consumes the arm
before feedback is processed. -/
def choose (threshold : ℕ) (s : State) (proposal : Option Key) : Option Key × State :=
  match proposal with
  | none => (none, s)
  | some key =>
    if s.effective = some key ∧ threshold ≤ s.misses then
      (some key.other, initial)
    else (some key, s)

def observe (s : State) (executed : Option Key) (effect : Bool) : State :=
  match executed with
  | none => ⟨s.effective, 0⟩
  | some key =>
    if effect then ⟨some key, 0⟩
    else if s.effective = some key then ⟨some key, s.misses + 1⟩
    else ⟨s.effective, 0⟩

def step (threshold : ℕ) (s : State) (proposal : Option Key) (effect : Bool) :
    Option Key × State :=
  let (executed, armed) := choose threshold s proposal
  (executed, observe armed executed effect)

theorem wait_never_replaced (threshold : ℕ) (s : State) :
    choose threshold s none = (none, s) := rfl

theorem unarmed_ineffective (threshold : ℕ) (proposal : Option Key) :
    step threshold initial proposal false = (proposal, initial) := by
  cases proposal <;> simp [step, choose, observe, initial]

/-- An uninterrupted sequence without observed effects cannot make the
unarmed policy try another key. -/
theorem unarmed_until_effect (threshold : ℕ) (proposals : List (Option Key)) :
    proposals.foldl (fun s proposal => (step threshold s proposal false).2) initial =
      initial := by
  induction proposals with
  | nil => rfl
  | cons proposal rest ih => simpa [List.foldl, unarmed_ineffective] using ih

theorem ineffective_override_disarms (threshold : ℕ) (s : State) (key : Key)
    (armed : s.effective = some key) (enough : threshold ≤ s.misses) :
    step threshold s (some key) false = (some key.other, initial) := by
  simp [step, choose, observe, initial, armed, enough]

def afterMisses (threshold : ℕ) (key : Key) : ℕ → State
  | 0 => observe initial (some key) true
  | n + 1 => (step threshold (afterMisses threshold key n) (some key) false).2

/-- After a successful key observation, any number of consecutive ineffective
executions of that same proposal up to the threshold accumulates exactly
one miss per opportunity. The next equal proposal then tries the other key. -/
theorem consecutive_misses (threshold : ℕ) (key : Key) (n : ℕ)
    (within : n ≤ threshold) :
    afterMisses threshold key n = ⟨some key, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [afterMisses, ih (by omega)]
    have below : ¬ threshold ≤ n := by omega
    simp [step, choose, observe, below]

theorem next_after_threshold_tries_other (threshold : ℕ) (key : Key) :
    choose threshold (afterMisses threshold key threshold) (some key) =
      (some key.other, initial) := by
  rw [consecutive_misses threshold key threshold (Nat.le_refl _)]
  simp [choose]

/-- Success after a test re-arms the controller around the executed key,
independent of the key originally proposed by the native host. -/
theorem effective_execution_rearms (threshold : ℕ) (s : State) (proposal : Option Key)
    (key : Key) (executed : (choose threshold s proposal).1 = some key) :
    step threshold s proposal true = (some key, ⟨some key, 0⟩) := by
  simp [step, executed, observe]

def credit (s : State) : ℕ := if s.effective.isSome then 1 else 0

def overrideCost (proposed executed : Option Key) : ℕ :=
  if proposed = executed then 0 else 1

/-- An override spends the outstanding credit. An observed effect can
replenish at most one unit per opportunity. -/
theorem step_budget (threshold : ℕ) (s : State) (proposal : Option Key) (effect : Bool) :
    overrideCost proposal (step threshold s proposal effect).1 +
        credit (step threshold s proposal effect).2 ≤
      credit s + (if effect then 1 else 0) := by
  rcases s with ⟨armed, misses⟩
  cases armed with
  | none =>
    cases proposal <;> cases effect <;> simp [step, choose, observe, credit, overrideCost]
  | some armed =>
    cases proposal with
    | none => cases effect <;> simp [step, choose, observe, credit, overrideCost]
    | some proposed =>
      cases armed <;> cases proposed <;> cases effect <;>
        by_cases enough : threshold ≤ misses <;>
        simp [step, choose, observe, credit, overrideCost, initial, Key.other, enough]

/-- Return the number of interventions and the final controller state. -/
def run (threshold : ℕ) (s : State) : List (Option Key × Bool) → ℕ × State
  | [] => (0, s)
  | (proposal, effect) :: rest =>
    let (executed, next) := step threshold s proposal effect
    let (cost, final) := run threshold next rest
    (overrideCost proposal executed + cost, final)

theorem run_budget (threshold : ℕ) (s : State) (trace : List (Option Key × Bool)) :
    (run threshold s trace).1 + credit (run threshold s trace).2 ≤
      credit s + (trace.filter fun entry => entry.2).length := by
  induction trace generalizing s with
  | nil => simp [run]
  | cons entry rest ih =>
    rcases entry with ⟨proposal, effect⟩
    have once := step_budget threshold s proposal effect
    have later := ih (step threshold s proposal effect).2
    cases effect <;> simp [run] at * <;> omega

end Research.ActionChoice.BoundedRecovery
