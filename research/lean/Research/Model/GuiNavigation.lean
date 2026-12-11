import Research.Model.PaddleMotor

/-! A reference for a first, keyboard-only desktop navigation assay.
A decoder can constrain the actuator. Goal selection and pixel perception
are separate, testable properties of the proposed policy. -/

namespace Research.GuiNavigation

inductive Action where
  | left | right | up | down | enter | escape | backspace
  deriving DecidableEq, Repr

private def actions : List Action := [.left, .right, .up, .down, .enter, .escape, .backspace]

private def eligible (spikes : Action → Nat) (minimum margin : Nat) (key : Action) : Bool :=
  decide (max 1 minimum ≤ spikes key) &&
    actions.all fun other => decide (other = key ∨ spikes other + max 1 margin ≤ spikes key)

/-- Require both a positive count and an explicit lead over every other
allowed action. Return idle when the evidence is insufficient. -/
def decode (spikes : Action → Nat) (minimum margin : Nat) : Option Action :=
  match actions.filter (eligible spikes minimum margin) with
  | [key] => some key
  | _ => none

private theorem all_actions (a : Action) : a ∈ actions := by cases a <;> decide

private theorem eligible_iff (spikes : Action → Nat) (minimum margin : Nat) (key : Action) :
    eligible spikes minimum margin key = true ↔ max 1 minimum ≤ spikes key ∧
      ∀ other, other ≠ key → spikes other + max 1 margin ≤ spikes key := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, all_actions,
    true_implies]
  constructor
  · exact fun ⟨floor, lead⟩ => ⟨floor, fun other h => (lead other).resolve_left h⟩
  · intro ⟨floor, lead⟩
    refine ⟨floor, fun other => ?_⟩
    by_cases same : other = key
    · exact .inl same
    · exact .inr (lead other same)

/-- In the desktop profile the existing unique-count winner with a threshold
of three implements the reference rule. First-spike timing cannot break ties. -/
theorem desktop_iff (spikes : Action → Nat) (key : Action) :
    decode spikes 3 1 = some key ↔ 3 ≤ spikes key ∧
      ∀ other, other ≠ key → spikes other < spikes key := by
  change _ ↔ max 1 3 ≤ spikes key ∧ ∀ other, other ≠ key → spikes other + max 1 1 ≤ spikes key
  rw [← eligible_iff]
  unfold decode
  constructor
  · intro winner
    split at winner
    · rename_i k filtered
      cases winner
      have mem : key ∈ actions.filter (eligible spikes 3 1) := by simp [filtered]
      exact (List.mem_filter.mp mem).2
    · cases winner
  · intro ok
    have unique : actions.filter (eligible spikes 3 1) = actions.filter (fun a => decide (a = key)) := by
      apply List.filter_congr
      intro a _
      by_cases same : a = key
      · simp [same, ok]
      · have lower := ((eligible_iff _ _ _ _).mp ok).2 a same
        have fails : eligible spikes 3 1 a ≠ true := by
          intro other
          have higher := ((eligible_iff _ _ _ _).mp other).2 key (Ne.symm same)
          omega
        simp [same, fails]
    rw [unique]
    cases key <;> rfl

inductive Key where
  | arrowLeft | arrowRight | arrowUp | arrowDown | enter | escape | backspace | modifier
  deriving DecidableEq, Repr

def Action.key : Action → Key
  | .left => .arrowLeft
  | .right => .arrowRight
  | .up => .arrowUp
  | .down => .arrowDown
  | .enter => .enter
  | .escape => .escape
  | .backspace => .backspace

/-- Each decision emits at most one key. There is no modifier channel
in the navigation actuator; a release must follow each emitted pulse. -/
def output (spikes : Action → Nat) (minimum margin : Nat) : Option Key :=
  (decode spikes minimum margin).map Action.key

theorem no_modifier (spikes : Action → Nat) (minimum margin : Nat) :
    output spikes minimum margin ≠ some .modifier := by
  unfold output
  cases decode spikes minimum margin with
  | none => decide
  | some action => cases action <;> decide

example : decode (fun _ => 0) 0 0 = none := by decide
example : decode (fun _ => 12) 3 2 = none := by decide
example : decode (fun a => if a = .right then 12 else 11) 3 2 = none := by decide
example : decode (fun a => if a = .right then 12 else 10) 3 2 = some .right := by decide
example : output (fun a => if a = .backspace then 3 else 2) 3 1 = some .backspace := by decide

/-- Paired trials expose a target-independent direction bias. A
deterministic policy receiving identical observations cannot choose
left in one trial and right in its matched counterpart. -/
theorem paired_first_action_requires_distinct_observations {Observation : Type}
    (policy : Observation → Option Action) {leftTrial rightTrial : Observation}
    (leftCorrect : policy leftTrial = some .left)
    (rightCorrect : policy rightTrial = some .right) :
    leftTrial ≠ rightTrial := by
  intro same
  rw [same, rightCorrect] at leftCorrect
  cases leftCorrect

theorem increasing_size_preserves_observation_collision {Observation : Type}
    (policy : Nat → Observation → Option Action) (neurons : Nat)
    {leftTrial rightTrial : Observation} (same : leftTrial = rightTrial) :
    ¬ (policy neurons leftTrial = some .left ∧ policy neurons rightTrial = some .right) := by
  intro both
  exact paired_first_action_requires_distinct_observations (policy neurons)
    both.1 both.2 same

/-- Reference for the seven-cell assay after extracting the cursor
and target from the image. This receives positions, not raw pixels. -/
def toward (cursor target : Nat) : Option Action :=
  if cursor < target then some .right
  else if target < cursor then some .left
  else none

def apply (cursor : Nat) (action : Option Action) : Nat :=
  match action with
  | some .left => cursor - 1
  | some .right => cursor + 1
  | _ => cursor

def distance (cursor target : Nat) : Nat := (cursor - target) + (target - cursor)

theorem reference_step_decreases_distance {cursor target : Nat} (different : cursor ≠ target) :
    distance (apply cursor (toward cursor target)) target + 1 = distance cursor target := by
  unfold toward
  split
  · simp [apply, distance]
    omega
  · split
    · simp [apply, distance]
      omega
    · omega

example : toward 3 1 = some .left ∧ toward 3 5 = some .right := by decide

open Research.PaddleMotor

/-- In the calibrated A/D assay a position comparator selects a displacement.
The motor binding comes from the observed effect of the port. -/
def calibratedStep (reversed : Bool) (seenA : Direction) (cursor target : Nat) : Nat :=
  let desired := if cursor < target then Direction.right else Direction.left
  let actual := motion reversed (fromEffect seenA desired)
  if cursor = target then cursor
  else apply cursor (some (if actual = .right then .right else .left))

/-- Conditional on correct vision and a valid binding, either keyboard layout
reaches the target in the shortest number of moves. -/
theorem calibrated_reaches (reversed : Bool) (cursor target : Nat) :
    let step := fun x => calibratedStep reversed (motion reversed .a) x target
    step^[distance cursor target] cursor = target := by
  intro step
  suffices ∀ n x, distance x target = n → step^[n] x = target from
    this _ cursor rfl
  intro n
  induction n with
  | zero =>
    intro x h
    unfold distance at h
    have same : x = target := by omega
    exact same
  | succ n ih =>
    intro x h
    have different : x ≠ target := by
      intro same
      simp [distance, same] at h
    have move : step x = apply x (toward x target) := by
      simp only [step, calibratedStep, observed_effect_is_sufficient, ite_eq_right different]
      by_cases right : x < target
      · simp [toward, right]
      · have left : target < x := by omega
        simp [toward, right, left]
    rw [Function.iterate_succ_apply, move]
    apply ih
    have := reference_step_decreases_distance different
    omega

end Research.GuiNavigation
