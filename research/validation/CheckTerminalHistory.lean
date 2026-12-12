import Std

/-! H107/H108. A passive controller reads the archived frames and copies.
A live controller changes the next physical history. All random tapes,
delays, resets and other laboratory inputs must be fixed in the model.
The underlying state of a real guest is not certified by these statements. -/
namespace Research.TerminalHistory

variable {K V G L S : Type}

abbrev Proposals (K : Type) := Nat → Option K

inductive Gate (K : Type) where
  | own
  | observe (demo : Option K)

abbrev Lab (L K : Type) := Nat → L × Gate K

/-- Only the action delivered on behalf of the controller is copied. -/
def own : Gate K → Option K → Option K
  | .own, key => key
  | .observe _, _ => none

def physical : Gate K → Option K → Option K
  | .own, key => key
  | .observe demo, _ => demo

theorem suppressed (demo a b : Option K) :
    physical (.observe demo) a = physical (.observe demo) b ∧
    own (.observe demo) a = none ∧ own (.observe demo) b = none := ⟨rfl, rfl, rfl⟩

structure Guest (G L K V : Type) where
  start : G
  pending : Option K
  view : G → L → V
  advance : G → L → Option K → G

variable (env : Guest G L K V)

def sent (lab : Lab L K) (p : Proposals K) (t : Nat) := physical (lab t).2 (p t)

/-- Guest state and pending copy before the next observation. -/
def before (lab : Lab L K) (p : Proposals K) : Nat → G × Option K
  | 0 => (env.start, env.pending)
  | t+1 => (env.advance (before lab p t).1 (lab t).1 (sent lab p t), own (lab t).2 (p t))

def input (lab : Lab L K) (p : Proposals K) (t : Nat) : V × Option K :=
  (env.view (before env lab p t).1 (lab t).1, (before env lab p t).2)

/-- Even different controllers see the same frame and own copy up to
and including the first different delivered action. Hidden proposals
during demonstrations need never agree. -/
theorem environment_prefix (x y : Lab L K) (a b : Proposals K) (t : Nat)
    (control : ∀ j ≤ t, x j = y j) (actions : ∀ j < t, sent x a j = sent y b j) :
    ∀ j ≤ t, input env x a j = input env y b j := by
  have state (j : Nat) (hj : j ≤ t) : before env x a j = before env y b j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have le := Nat.le_of_succ_le hj
      have eq := actions j hj
      have copy : own (x j).2 (a j) = own (y j).2 (b j) := by
        unfold sent at eq
        rw [control j le] at eq ⊢
        cases h : (y j).2 with
        | own => rw [h] at eq; exact eq
        | observe => rfl
      rw [before, before, ih le, copy, eq, control j le]
  intro j hj
  rw [input, input, state j hj, control j hj]

abbrev Controller (S V K : Type) := S → (V × Option K) → S × Option K
abbrev Tape (V K : Type) := Nat → V × Option K
variable (step : Controller S V K) (seed : S)

def memory (tape : Tape V K) : Nat → S
  | 0 => seed
  | t+1 => (step (memory tape t) (tape t)).1

def choice (tape : Tape V K) (t : Nat) := (step (memory step seed tape t) (tape t)).2

theorem same_inputs (x y : Tape V K) (t : Nat) (same : ∀ j ≤ t, x j = y j) :
    choice step seed x t = choice step seed y t := by
  have state (j : Nat) (hj : j ≤ t) : memory step seed x j = memory step seed y j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have le := Nat.le_of_succ_le hj
      rw [memory, memory, ih le, same j le]
  rw [choice, choice, state t (Nat.le_refl t), same t (Nat.le_refl t)]

variable (lab : Lab L K)

/-- Closed-loop consistency. Only past actions enter the current input. -/
def Closed (p : Proposals K) :=
  ∀ t, p t = choice step seed (input env lab p) t

/-- Passive evaluation uses only the reference run's history. -/
def passive (reference : Proposals K) : Proposals K :=
  choice step seed (input env lab reference)

/-- A passive change relative to the reference predicts the first change in
live action, if all earlier physical actions agreed and the environment and
initial state are matched. The reference need not follow this controller. -/
theorem passive_prefix (reference live : Proposals K) (closed : Closed env step seed lab live)
    (t : Nat) (matched : ∀ j < t, sent lab (passive env step seed lab reference) j =
      sent lab reference j) :
    ∀ j ≤ t, live j = passive env step seed lab reference j := by
  have agreement (i : Nat) (hi : i ≤ t) : ∀ j ≤ i, live j = passive env step seed lab reference j := by
    induction i with
    | zero =>
      intro j hj
      have eq : j = 0 := by omega
      subst j
      rw [closed 0]
      rfl
    | succ i ih =>
      intro j hj
      have earlier := ih (Nat.le_of_succ_le hi)
      rw [closed j]
      apply same_inputs
      apply environment_prefix env lab lab live reference j (fun _ _ => rfl)
      intro k hk
      have eq := matched k (by omega)
      unfold sent at eq ⊢
      rw [earlier k (by omega)]
      exact eq
  exact agreement t (Nat.le_refl t)

theorem first_change (reference live : Proposals K) (closed : Closed env step seed lab live)
    (t : Nat) (matched : ∀ j < t, sent lab (passive env step seed lab reference) j =
      sent lab reference j)
    (changed : sent lab (passive env step seed lab reference) t ≠ sent lab reference t) :
    (∀ j < t, sent lab live j = sent lab reference j) ∧ sent lab live t ≠ sent lab reference t := by
  have eq (j : Nat) (hj : j ≤ t) : sent lab live j = sent lab (passive env step seed lab reference) j := by
    unfold sent
    rw [passive_prefix env step seed lab reference live closed t matched j hj]
  exact ⟨fun j hj => (eq j (Nat.le_of_lt hj)).trans (matched j hj),
         fun h => changed ((eq t (Nat.le_refl t)).symm.trans h)⟩

section Example

private def desk : Guest Bool Unit Bool Bool :=
  ⟨false, none, fun screen _ => screen, fun _ _ key => key.getD false⟩
private def schedule : Lab Unit Bool := fun _ => ((), .own)
private def controller : Controller Bool Bool Bool :=
  fun first x => (false, some (first || (x.1 && x.2.getD false)))
private def archive : Proposals Bool := fun _ => some false
private def real : Proposals Bool := fun _ => some true

/-- The first hypothetical key differs from the original one. On the next
step the original screen and foreign action copy make the passive decision
differ from the live one. The live controller is deterministic. -/
theorem divergence :
    Closed desk controller true schedule real ∧
    passive desk controller true schedule archive 0 = real 0 ∧
    real 0 ≠ archive 0 ∧
    input desk schedule archive 1 = (false, some false) ∧
    input desk schedule real 1 = (true, some true) ∧
    passive desk controller true schedule archive 1 ≠ real 1 := by
  refine ⟨?_, rfl, by decide, rfl, rfl, by decide⟩
  intro t
  cases t <;> rfl

private def fixedView : Guest Bool Unit Bool Bool := {desk with view := fun _ _ => true}

/-- A changed echo suffices even if every displayed frame is identical. -/
theorem echo_only :
    Closed fixedView controller true schedule real ∧
    (∀ t, (input fixedView schedule archive t).1 = (input fixedView schedule real t).1) ∧
    passive fixedView controller true schedule archive 0 = real 0 ∧
    passive fixedView controller true schedule archive 1 ≠ real 1 := by
  refine ⟨?_, fun _ => rfl, rfl, by decide⟩
  intro t
  cases t <;> rfl

end Example
end Research.TerminalHistory
