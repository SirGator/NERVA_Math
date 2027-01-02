module

public import Mathlib

@[expose] public section

/-! E-35 uses two early forecast spikes to select an isolated motor probe
and the corrected sensor response to strengthen local contacts. -/
namespace Research.LocalDynamics.EndogenousProbe

def bit (value : Bool) : ℤ :=
  if value then 1 else 0

def orCell (x y : Bool) : Bool :=
  decide (4 ≤ 5 * bit x + 5 * bit y)

/-- Express the two inputs of 5/2 and the threshold 4 in eighths. -/
def andCell (x y : Bool) : Bool :=
  decide (8 ≤ 5 * bit x + 5 * bit y)

theorem or_cell_correct (x y : Bool) : orCell x y = (x || y) := by
  cases x <;> cases y <;> decide

theorem and_cell_correct (x y : Bool) : andCell x y = (x && y) := by
  cases x <;> cases y <;> decide

def motorDrive (ownContext x y : Bool) : ℤ :=
  5 * bit ownContext - 3 * bit (orCell x y) + 3 * bit (andCell x y)

def motorFires (ownContext x y : Bool) : Bool :=
  decide (4 ≤ motorDrive ownContext x y)

theorem motor_fires_iff (ownContext x y : Bool) :
    motorFires ownContext x y = true ↔ ownContext = true ∧ x = y := by
  cases ownContext <;> cases x <;> cases y <;> decide

def sensorDrive (direct echo copy : Bool) : ℤ :=
  5 * bit direct + 5 * bit echo - 5 * bit copy

def sensorFires (direct echo copy : Bool) : Bool :=
  decide (4 ≤ sensorDrive direct echo copy)

theorem matched_copy_corrects_sensor (direct echo : Bool) :
    sensorFires direct echo echo = direct := by
  cases direct <;> cases echo <;> decide

/-- Without a copy, an echo can produce the same potential as a direct hit. -/
theorem uncancelled_echo_alias :
    sensorDrive false true false = sensorDrive true false false ∧
      sensorFires false true false = true := by decide

abbrev Weights := ℕ × ℕ
abbrev Answer := Bool × Bool

def allowedWeight (weight : ℕ) : Prop :=
  weight = 1 ∨ weight = 3 ∨ weight = 5

def update (learning answer : Bool) (weight : ℕ) : ℕ :=
  if learning && answer then min 5 (weight + 2) else weight

theorem update_preserves_allowed {weight : ℕ} (allowed : allowedWeight weight)
    (learning answer : Bool) : allowedWeight (update learning answer weight) := by
  rcases allowed with rfl | rfl | rfl <;> cases learning <;> cases answer <;>
    norm_num [allowedWeight, update]

theorem update_le_five {weight : ℕ} (bounded : weight ≤ 5)
    (learning answer : Bool) : update learning answer weight ≤ 5 := by
  by_cases fired : learning && answer
  · rw [update, ite_eq_left fired]
    exact min_le_left _ _
  · rwa [update, ite_eq_right fired]

def forecast (weights : Weights) : Answer :=
  (decide (4 ≤ weights.1), decide (4 ≤ weights.2))

def probes (context : Bool) (weights : Weights) : Bool :=
  motorFires context (forecast weights).1 (forecast weights).2

def visit (learning context : Bool) (weights : Weights) (answer : Answer) : Weights :=
  if probes context weights then
    (update learning answer.1 weights.1, update learning answer.2 weights.2)
  else
    weights

def start : Weights := (1, 1)

theorem visit_preserves_allowed (learning context : Bool)
    (weights : Weights) (answer : Answer)
    (left : allowedWeight weights.1) (right : allowedWeight weights.2) :
    allowedWeight (visit learning context weights answer).1 ∧
      allowedWeight (visit learning context weights answer).2 := by
  by_cases tested : probes context weights
  · simpa only [visit, ite_eq_left tested] using And.intro
      (update_preserves_allowed left learning answer.1)
      (update_preserves_allowed right learning answer.2)
  · simpa only [visit, ite_eq_right tested] using And.intro left right

theorem rest_is_fixed {context : Bool} {weights : Weights}
    (rest : probes context weights = false) (learning : Bool) (answer : Answer) :
    visit learning context weights answer = weights := by
  simp [visit, rest]

/-- With one deterministic positive response, two visits raise that contact
from 1 through 3 to 5. The third visit is silent. -/
theorem two_visits_resolve (answer : Answer) (unique : answer.1 ≠ answer.2) :
    let first := visit true true start answer
    let second := visit true true first answer
    probes true start = true ∧ probes true first = true ∧
      forecast second = answer ∧ probes true second = false := by
  rcases answer with ⟨left, right⟩
  cases left <;> cases right <;>
    first | exact (unique rfl).elim | decide

theorem resolved_state_is_fixed (answer : Answer) (unique : answer.1 ≠ answer.2)
    (later : Answer) :
    let second := visit true true (visit true true start answer) answer
    visit true true second later = second :=
  rest_is_fixed (two_visits_resolve answer unique).2.2.2 true later

theorem no_learning_is_fixed (context : Bool) (weights : Weights) (answer : Answer) :
    visit false context weights answer = weights := by
  rcases weights with ⟨left, right⟩
  by_cases tested : probes context (left, right) <;> simp [visit, update, tested]

/-- Turning learning off, with the same observations, leaves the probe
available after two visits. -/
theorem two_visits_without_learning_keep_probing (answer : Answer) :
    probes true (visit false true (visit false true start answer) answer) = true := by
  rw [no_learning_is_fixed, no_learning_is_fixed]
  decide

theorem tied_forecasts_keep_probing (weight : ℕ) :
    probes true (weight, weight) = true :=
  (motor_fires_iff _ _ _).mpr ⟨rfl, rfl⟩

theorem symmetric_answer_preserves_tie (learning context : Bool) (weight : ℕ) (answer : Bool) :
    (visit learning context (weight, weight) (answer, answer)).1 =
      (visit learning context (weight, weight) (answer, answer)).2 := by
  unfold visit
  split_ifs <;> rfl

theorem empty_or_double_answers_keep_probing (answer : Bool) (visits : ℕ) :
    probes true (((visit true true · (answer, answer))^[visits]) start) = true := by
  have tied : ∀ n : ℕ,
      (((visit true true · (answer, answer))^[n]) start).1 =
      (((visit true true · (answer, answer))^[n]) start).2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        let prior := ((visit true true · (answer, answer))^[n]) start
        change (visit true true prior (answer, answer)).1 =
          (visit true true prior (answer, answer)).2
        have pair : prior = (prior.1, prior.1) := Prod.ext rfl ih.symm
        rw [pair]
        exact symmetric_answer_preserves_tie true true prior.1 answer
  have equal := tied visits
  exact (motor_fires_iff _ _ _).mpr ⟨rfl, by simp only [forecast, equal]⟩

end Research.LocalDynamics.EndogenousProbe
