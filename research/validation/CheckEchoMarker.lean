import Std

/-! E9c. The evaluator assigns targets and feedback. These symbols do
not denote model inputs. In a paired intervention, `read` is the response
to a rendered marker with all other conditions held fixed, including
the state before marker exposure, cue, clock and any source of randomness.
-/
namespace Research.EchoMarker

inductive Cue | left | both | right deriving DecidableEq
inductive Action | a | d | silent deriving DecidableEq
inductive Mark | p | q deriving DecidableEq
inductive Arm | N | P | Q | S deriving DecidableEq
inductive Step | first | second | third deriving DecidableEq

def target : Cue → Action | .both => .d | _ => .a
def flip : Mark → Mark | .p => .q | .q => .p

/-- The second entry of each group is the control marker on step two. -/
def groups : List (Cue × Mark) :=
  [(.left,.p), (.both,.p), (.right,.q), (.both,.q),
   (.left,.q), (.both,.q), (.right,.p), (.both,.p)]

def pCode (c : Cue) (previous : Action) :=
  if previous = target c then Mark.p else Mark.q

def marker (arm : Arm) (step : Step) (g : Cue × Mark) (previous : Action) : Option Mark :=
  match arm, step with
  | .N, _ | _, .first => none
  | .P, _ => some (pCode g.1 previous)
  | .Q, _ => some (flip (pCode g.1 previous))
  | .S, .second => some g.2
  | .S, .third => some (flip g.2)

def exampleAt (c : Cue) (first : Action) (step : Step) : Option Action :=
  if step = .second ∧ first ≠ target c then some (target c) else none

theorem schedule :
    let cues := groups.map Prod.fst
    cues = [.left,.both,.right,.both,.left,.both,.right,.both] ∧
    groups.map Prod.snd = [.p,.p,.q,.q,.q,.q,.p,.p] ∧
    (cues.flatMap fun c => [c,c,c]).length = 24 := by decide

theorem interventions (g : Cue × Mark) (first previous : Action) (arm : Arm) (step : Step) :
    marker arm .first g previous = none ∧ marker .N step g previous = none ∧
    marker .S .second g first = some g.2 ∧ marker .S .third g previous = some (flip g.2) ∧
    exampleAt g.1 first .first = none ∧ exampleAt g.1 first .third = none ∧
    (exampleAt g.1 first .second = some (target g.1) ↔ first ≠ target g.1) := by
  cases arm <;> simp [marker, exampleAt]

/-- At each feedback step, conditioning on either control marker still
leaves one left, one right and two doubles. Across the steps the two
markers in each group are deterministically opposite. -/
def control (third : Bool) (g : Cue × Mark) := if third then flip g.2 else g.2

theorem balance (third : Bool) (m : Mark) :
    let cues := (groups.filter fun g => control third g == m).map Prod.fst
    cues.length = 4 ∧ cues.count .left = 1 ∧ cues.count .right = 1 ∧
    cues.count .both = 2 ∧ (cues.map target).count .a = 2 ∧ (cues.map target).count .d = 2 := by
  cases third <;> cases m <;> decide

def hits (third : Bool) (read : Mark → Action) :=
  groups.countP fun g => read (control third g) == target g.1

/-- A fixed response depending only on the current S marker can score
at most four of eight per step. No such bound follows for a learner
that also sees the cue, a demonstration or its own changing state. -/
theorem marker_only (third : Bool) (read : Mark → Action) :
    hits third read ≤ 4 ∧
    (hits third read = 4 ↔ read .p ≠ .silent ∧ read .q ≠ .silent) := by
  have two : read = fun m => if m = .p then read .p else read .q := by
    funext m
    cases m <;> rfl
  rw [two]
  cases third <;> cases h : read .p <;> cases k : read .q <;> decide

/-- The actual previous actions can differ across histories. Opposite
protocols then need not expose different markers on the same cue. -/
theorem same_marker_iff (c : Cue) (pPrev qPrev : Action) :
    pCode c pPrev = flip (pCode c qPrev) ↔
      (pPrev = target c ↔ qPrev ≠ target c) := by
  by_cases hp : pPrev = target c <;> by_cases hq : qPrev = target c <;>
    simp [pCode, hp, hq, flip]

def credit (c : Cue) (reply : Action) : Int := if reply = target c then 1 else 0
def advantage (read : Mark → Action) (c : Cue) (m : Mark) :=
  credit c (read m) - credit c (read (flip m))

/-- The paired contrast alone cannot distinguish help by the designated
marker from harm by its opposite. The no-marker copy resolves the two
cases for a strict gain in binary correctness. -/
theorem contrast (read : Mark → Action) (c : Cue) (m : Mark) (absent : Action)
    (gain : 0 < advantage read c m) :
    read m = target c ∧ read (flip m) ≠ target c ∧
      ((absent ≠ target c ∧ credit c (read m) - credit c absent = 1) ∨
       (absent = target c ∧ credit c absent - credit c (read (flip m)) = 1)) := by
  by_cases good : read m = target c <;> by_cases bad : read (flip m) = target c <;>
    simp [advantage, credit, good, bad] at gain
  by_cases blank : absent = target c <;> simp [credit, good, bad, blank]

/-- A switch of action only witnesses sensitivity to the visible signal.
Keeping the same previous answer and state while reversing the assignment
negates the paired change in correctness. -/
theorem swap (read : Mark → Action) (c : Cue) (previous : Action) :
    let m := pCode c previous
    (read m ≠ read (flip m) ↔ read .p ≠ read .q) ∧
      advantage read c m = -advantage read c (flip m) := by
  intro m
  cases m <;> simp [advantage, flip, ne_comm] <;> omega

/-- With the same cue and previous correctness, both assignments can
benefit strictly from their own marker only if the response tables differ.
A different effective state does not identify which part of training caused it. -/
theorem different_states {State : Type} (read : State → Mark → Action)
    (s t : State) (c : Cue) (previous : Action)
    (p : 0 < advantage (read s) c (pCode c previous))
    (q : 0 < advantage (read t) c (flip (pCode c previous))) : s ≠ t := by
  rintro rfl
  rw [(swap (read s) c previous).2] at p
  omega

/-- A fixed marker-to-key association flips every answer under exchange.
When the previous key was always a, this rule even answers every P cue
correctly. It fails on those same P cues after previous key d. -/
def shortcut : Mark → Action | .p => .a | .q => .d

theorem sensitivity_without_revision (c : Cue) (previous : Action) :
    shortcut (pCode c previous) ≠ shortcut (flip (pCode c previous)) ∧
    shortcut (pCode c .a) = target c ∧ shortcut (pCode c .d) ≠ target c := by
  cases c <;> cases previous <;> decide

/-- The pair of a previous key and a reliable correctness
bit identifies the target with exactly two possible answers. Silence
leaves both targets possible. These are decoding examples only. -/
def keepOrSwitch (previous : Action) : Mark → Action
  | .p => previous
  | .q => match previous with | .a => .d | .d => .a | .silent => .silent

theorem two_keys (c : Cue) (previous : Action) (key : previous ≠ .silent) :
    keepOrSwitch previous (pCode c previous) = target c ∧
    keepOrSwitch previous (flip (pCode c previous)) ≠ target c := by
  cases previous <;> cases c <;> first | contradiction | decide

theorem silence_ambiguous :
    pCode .left .silent = pCode .both .silent ∧ target .left ≠ target .both := by decide

end Research.EchoMarker
