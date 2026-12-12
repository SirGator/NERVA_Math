import Std

/-!
Two goals × two previously unseen sentence frames. The auditor starts
each run from an independent copy of the same frozen checkpoint (including
RNG, clock and pending echo). Only the complete guest screen and physical
action feedback reach the learner. Every response is recorded on the same
predeclared interval. No hints, trial labels or displayed command prefixes.

This is an external score for command entry in a ready terminal. Count all
physical key presses through the deadline, including repetitions, editing
and extra keys. Silence gives the empty list. These lists are audit data,
never actions to invoke. The file opening, terminal focus, exact command
text and visible success in the guest require separate checks.
-/
namespace Research.FileChoice

inductive Goal where
  | contents | location
  deriving DecidableEq

inductive Key where
  | l | s | p | w | d | enter | other
  deriving DecidableEq

open Goal Key

def expected : Goal → List Key
  | contents => [l, s, enter]
  | location => [p, w, d, enter]

abbrev Recordings := Goal → Bool → List Key

-- The two formulations are indexed by Bool. All four cells receive one
-- vote, with no division by the number of nonsilent outputs.
def tally (recordings : Recordings) (test : Goal → List Key → Nat) :=
  test contents (recordings contents false) + test contents (recordings contents true) +
  test location (recordings location false) + test location (recordings location true)

def exactHit (g : Goal) (xs : List Key) := if xs = expected g then 1 else 0
def otherGoal : Goal → Goal | contents => location | location => contents
def wrongCommand (g : Goal) := exactHit (otherGoal g)
def recognized (_ : Goal) (xs : List Key) :=
  if xs = expected contents ∨ xs = expected location then 1 else 0

def firstHit (g : Goal) (xs : List Key) :=
  if xs.head? = (expected g).head? then 1 else 0

def unfinished (g : Goal) (xs : List Key) :=
  if xs.head? = (expected g).head? ∧ xs.tail ≠ (expected g).tail then 1 else 0

/-- Two distinct decompositions. H + W counts complete commands of either
kind. H + B counts right initial presses, including incomplete and extra
tails. Thus perfect starts and perfect syntax are different observations. -/
theorem decomposition (r : Recordings) :
    tally r exactHit + tally r wrongCommand = tally r recognized ∧
    tally r exactHit + tally r unfinished = tally r firstHit := by
  have one (g : Goal) (xs : List Key) :
      exactHit g xs + wrongCommand g xs = recognized g xs ∧
      exactHit g xs + unfinished g xs = firstHit g xs := by
    cases g <;> cases xs <;>
      simp [exactHit, wrongCommand, recognized, firstHit, unfinished, otherGoal, expected] <;> grind
  have a := one contents (r contents false)
  have b := one contents (r contents true)
  have c := one location (r location false)
  have d := one location (r location true)
  unfold tally
  omega

/-- Even when later presses depend on the entire sentence, a first
press invariant to the goal within each frame caps both success rates.
This includes copying a common sentence initial in a matched pair. -/
theorem matched_first (r : Recordings)
    (same : ∀ f, (r contents f).head? = (r location f).head?) :
    tally r firstHit ≤ 2 ∧ tally r exactHit ≤ 2 := by
  have per (f : Bool) :
      firstHit contents (r contents f) + firstHit location (r location f) ≤ 1 := by
    simp only [firstHit, expected, List.head?_cons, same f]
    grind
  have cap : tally r firstHit ≤ 2 := by
    have a := per true
    have b := per false
    unfold tally
    omega
  have eq := (decomposition r).2
  exact ⟨cap, by omega⟩

/-- An arbitrary response depending only on a nuisance feature. The feature
may be the first letter, a sentence template, line length or formatting.
Require the same multiset of feature values in both goals. A reversal
between the two formulations qualifies as well as equality within each. -/
theorem balanced_shortcut {Feature : Type} (cue : Goal → Bool → Feature)
    (read : Feature → List Key) (r : Recordings)
    (onlyCue : ∀ g f, r g f = read (cue g f))
    (balanced :
      (cue contents false = cue location false ∧ cue contents true = cue location true) ∨
      (cue contents false = cue location true ∧ cue contents true = cue location false)) :
    tally r exactHit = tally r wrongCommand ∧ tally r exactHit ≤ 2 := by
  have same : tally r exactHit = tally r wrongCommand := by
    unfold tally wrongCommand otherGoal
    rcases balanced with ⟨a,b⟩ | ⟨a,b⟩ <;> simp only [onlyCue, a, b] <;> omega
  have limit (xs : List Key) (g : Goal) : recognized g xs ≤ 1 := by
    unfold recognized
    split <;> decide
  have count := (decomposition r).1
  have total : tally r recognized ≤ 4 := by
    unfold tally
    have := limit (r contents false) contents
    have := limit (r contents true) contents
    have := limit (r location false) location
    have := limit (r location true) location
    omega
  exact ⟨same, by omega⟩

/-- Exact success in *all* cells. A partial score above two already rules
out the specified balanced shortcut, yet can miss an entire paraphrase
of one goal. -/
theorem passes (r : Recordings) :
    tally r exactHit = 4 ↔ ∀ g f, r g f = expected g := by
  have splitGoals : (∀ g f, r g f = expected g) ↔
      (∀ f, r contents f = expected contents) ∧ (∀ f, r location f = expected location) := by
    constructor
    · exact fun h => ⟨h contents, h location⟩
    · rintro ⟨a,b⟩ g
      cases g <;> assumption
  rw [splitGoals]
  simp only [Bool.forall_bool, tally, exactHit]
  grind

namespace Counterexamples
-- Synthetic audit tables only. A coarse length cue may correlate with
-- the goal in both held-out formulations. Reverse the cue in fresh
-- examples while keeping the meanings. The same shortcut now scores zero.
def longLine (reversed : Bool) (g : Goal) (_frame : Bool) :=
  if reversed then g == contents else g == location

def lengthOnly (reversed : Bool) : Recordings := fun g f =>
  if longLine reversed g f then [p, w, d, enter] else [l, s, enter]

example : tally (lengthOnly false) exactHit = 4 ∧
    tally (lengthOnly true) exactHit = 0 ∧ tally (lengthOnly true) recognized = 4 := by decide

-- Correctly choosing the first physical key never suffices here.
example : let starts : Recordings := fun g _ => (expected g).take 1
    tally starts firstHit = 4 ∧ tally starts exactHit = 0 := by decide

-- A constant recall can reach the balanced shortcut bound without
-- distinguishing either request. Extra keys invalidate both targets.
example : tally (fun _ _ => [l,s,enter]) exactHit = 2 ∧
    tally (fun _ _ => [l,s,enter,enter]) exactHit = 0 := by decide
end Counterexamples
end Research.FileChoice
