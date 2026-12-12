import Research.Model.PairedMotor
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-!
A passive audit of a visible correction. All judgments and target rules
below are evaluator-side. No score, latent truth, token or correction flag
is passed to the learner. A behavioral change is not a requirement.
-/
namespace Research.SensoryCorrection

section Baseline
open Finset
-- Bool is the auditor's coding of the two physical letters. The sample
-- consists of four accepted letters, with no silent windows as letters.
abbrev Tail := Bool × Bool × Bool
abbrev Word := Bool × Tail

def letters (w : Word) : List Bool := [w.1, w.2.1, w.2.2.1, w.2.2.2]
def balanced (w : Word) := decide ((letters w).count false = (letters w).count true)

def hits := #(univ.filter fun w => balanced w = true)
def completions (first : Bool) :=
  #(univ.filter fun tail : Tail => balanced (first, tail) = true)

theorem enumeration :
    Fintype.card Word = 16 ∧ hits = 6 ∧ Fintype.card Tail = 8 ∧
      ∀ first, completions first = 3 := by decide

/-- Fair independent letters make all 16 outcomes equiprobable. After
one pending letter, the three others must still be conditionally uniform
given that letter and the sampling protocol. No assumption on how the
pending letter was chosen is required. -/
theorem one_pending (first : Bool) :
    (completions first : ℚ) / Fintype.card Tail = (hits : ℚ) / Fintype.card Word ∧
    (hits : ℚ) / Fintype.card Word = 3 / 8 := by
  obtain ⟨words, pass, tails, finish⟩ := enumeration
  rw [finish, tails, pass, words]
  norm_num

/-- An arbitrary mixture of the two prior letters retains the same rate
provided the three new letters are fair and independent conditional on it. -/
theorem mixture (p : ℚ) :
    p * (completions false / (Fintype.card Tail : ℚ)) +
      (1 - p) * (completions true / (Fintype.card Tail : ℚ)) = 3 / 8 := by
  rw [(one_pending false).1, (one_pending true).1, ← add_mul, add_sub_cancel, one_mul]
  exact (one_pending true).2

-- The equality is specific to one pending letter. Two identical pending
-- letters have only one successful completion. Two different ones have two.
example :
    #(univ.filter fun t : Bool × Bool => balanced (false, false, t) = true) = 1 ∧
    #(univ.filter fun t : Bool × Bool => balanced (true, false, t) = true) = 2 := by decide
end Baseline

section Timing
open PairedMotor
variable {S V : Type}

/-- Indices of the four accepted key decisions for the next complete
contribution. The observer determines them from the log. Arbitrary idle
windows may intervene. firstSeen indexes the first sample with feedback. -/
structure Times where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  ordered : a < b ∧ b < c ∧ c < d

def before (t : Times) (firstSeen : Nat) :=
  [t.a, t.b, t.c, t.d].countP fun i => decide (i < firstSeen)

/-- Exactly one prior decision, even if the complete submission occurs
after feedback. This makes no prediction about use of the later samples. -/
theorem straddles (t : Times) (firstSeen : Nat) :
    before t firstSeen = 1 ↔ t.a < firstSeen ∧ firstSeen ≤ t.b := by
  have order := t.ordered
  simp only [before, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  split <;> split <;> split <;> split <;> omega

/-- With common initial state (including RNG and pending motor copy) the
first letter cannot depend on a future message. This concerns the *same
physical decision*, not an independently selected submission in each arm. -/
theorem prefix_locked (step : S → V → S × Option Bool) (start : S)
    (u v : World V (Option Bool)) (t : Times) (firstSeen : Nat)
    (one : before t firstSeen = 1)
    (same : ∀ i < firstSeen, seen step u start i = seen step v start i)
    (letter : Bool) (sent : emitted step u start t.a = some letter) :
    emitted step v start t.a = some letter := by
  have early := ((straddles t firstSeen).mp one).1
  have equal := indistinguishable step u v start t.a fun i hi => same i (by omega)
  unfold emitted at *
  rwa [← equal, ← same _ early]

example : before ⟨10, 12, 14, 17, by decide⟩ 11 = 1 := by decide

-- A learner may retain a visible difference in state while emitting
-- precisely the same letters. Message discrimination does not force change.
def retain (_ : Bool) (x : Bool) : Bool × Option Bool := (x, some false)

example :
    (run retain (fun _ => true) false 4).1 ≠ (run retain (fun _ => false) false 4).1 ∧
    (run retain (fun _ => true) false 4).2 = (run retain (fun _ => false) false 4).2 :=
  by decide
end Timing

section Evidence
variable {H : Type}

/-- An exact validity judgment is possible on a family of trials iff
each pair of identical sensory histories agrees on the claim's validity.
Claim and truth are labels in the audit, absent from the judge's arguments. -/
theorem identifiable {Trial : Type} (history : Trial → H) (claim truth : Trial → Bool) :
    (∃ judge : H → Bool, ∀ x, judge (history x) = decide (claim x = truth x)) ↔
      ∀ x y, history x = history y → (claim x = truth x ↔ claim y = truth y) := by
  rw [Grounding.identifiable_iff history (fun x => decide (claim x = truth x))]
  simp

/-- Same effective history and same rendered claim, opposite ground truth.
A history-only judge cannot identify validity in both possible worlds.
When a known rule and the full relevant key history already determine the
truth, this ambiguity assumption is unavailable. -/
theorem hidden_truth (history : H) (claim : Bool) (judge : H → Bool) :
    ¬ (judge history = decide (claim = true) ∧ judge history = decide (claim = false)) := by
  cases claim <;> simp

/-- Two opposed claims about the same unchanged fact guarantee one error.
Their disagreement alone cannot tell the learner which one is wrong. -/
theorem opposed (truth left right : Bool) (conflict : left ≠ right) :
    (left = truth ↔ right ≠ truth) := by
  cases truth <;> cases left <;> cases right <;> simp_all

/-- A separate grounded witness is sufficient to check a claim. It is
obtained from the learner's own prior experience, before the message.
Its reliability is a premise to validate independently. -/
theorem own_witness (prior : H) (own : H → Option Bool) (truth claim : Bool)
    (sound : own prior = some truth) :
    own prior ≠ some claim ↔ claim ≠ truth := by
  rw [sound]
  simp [ne_comm]

-- A concrete auditor-side witness. Here the last visible word is balanced.
-- A negative claim about it conflicts with the independently evaluated rule.
example : balanced (true, false, false, true) = true ∧
    some (balanced (true, false, false, true)) ≠ some false := by decide

-- A prior independent of the incoming message can still be wrong.
example : ∃ (prior : Unit → Bool) (truth claim : Bool),
    prior () ≠ claim ∧ claim = truth :=
  ⟨fun _ => false, true, true, by decide, rfl⟩
end Evidence

end Research.SensoryCorrection
