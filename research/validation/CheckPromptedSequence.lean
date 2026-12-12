import Research.Model.PairedMotor

/-! Full demonstrations versus recall after a shared prefix.

Each trial starts at the same state (including RNG). Within an observation
class the environment returns identical effective inputs after identical
actions until the cutoff. The controller may learn, use its own feedback
and react to later cues. Only the evaluator sees the intended sequence.
-/
namespace Research.PromptedSequence
open Finset Grounding PairedMotor

variable {Trial Key View S Context : Type} [DecidableEq Key] [DecidableEq Context]

def complete (rows : Finset Trial) (goal reply : Trial → List Key) :=
  #(rows.filter fun t => goal t = reply t)

/-- Up to the cutoff each observation class can supply only one action
prefix. Count at most its most frequent target prefix, preserving duplicate
trials. At the final cutoff this counts whole answers. At an earlier cutoff
we must allow later demonstrations to separate the remaining suffixes. -/
theorem prefix_bound (rows : Finset Trial) (goal : Trial → List Key)
    (step : S → View → S × Key) (initial : S) (world : Trial → List Key → View)
    (observe : Trial → Context) {cutoff horizon : Nat} (time : cutoff ≤ horizon)
    (hidden : ∀ a b, observe a = observe b →
      ∀ xs, xs.length < cutoff → world a xs = world b xs) :
    complete rows goal (fun t => (run step (world t) initial horizon).2) ≤
      ceiling rows observe (fun t => (goal t).take cutoff) := by
  have fixed : ∃ read : Context → List Key,
      ∀ t, read (observe t) = (run step (world t) initial cutoff).2 := by
    apply (identifiable_iff observe (fun t => (run step (world t) initial cutoff).2)).mpr
    intro a b same
    apply congrArg Prod.snd
    by_contra diff
    obtain ⟨i, hi, _, ne⟩ := prefix_witness _ _ _ _ _ diff
    exact ne (hidden a b same _ (by rwa [← trace_length step (world a) initial i] at hi))
  obtain ⟨read, correct⟩ := fixed
  apply le_trans _ (hits_le_ceiling rows observe (fun t => (goal t).take cutoff) read)
  apply card_le_card
  intro t ht
  obtain ⟨inRows, perfect⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨inRows, ?_⟩
  simp only [perfect, trace_take step (world t) initial time, correct]

-- Synthetic external control. The four targets are 700, 701, 710, 711.
-- A stateless responder copies only the current demonstration, defaulting
-- to zero when it is hidden. No target is sent as a multi-key operation.
def target (t : Nat) := [7, t / 2, t % 2]
def showAt (visible : Nat → Bool) (t : Nat) (xs : List Nat) : Option Nat :=
  if visible xs.length then (target t)[xs.length]? else none

def score {State : Type} (step : State → Option Nat → State × Nat) (s : State)
    (visible : Nat → Bool) :=
  complete (range 4) target (fun t => (run step (showAt visible t) s 3).2)

def copy (_ : Unit) (cue : Option Nat) := ((), cue.getD 0)
def skipNext (i : Nat) := i != 1
def firstOnly (i : Nat) := i == 0

-- All three results use exactly the same controller. Both partial scores
-- attain the corresponding bounds below.
theorem sharp_example :
    score copy () (fun _ => true) = 4 ∧
    score copy () skipNext = 2 ∧ score copy () firstOnly = 1 := by decide

theorem withheld_limits (step : S → Option Nat → S × Nat) (s : S) :
    score step s skipNext ≤ 2 ∧ score step s firstOnly ≤ 1 := by
  constructor
  · apply (prefix_bound (range 4) target step s (showAt skipNext) (fun _ => ())
      (show 2 ≤ 3 by decide) ?_).trans (by decide)
    intro a b _ xs h
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at h
      simp [showAt, skipNext, show xs.length = 0 by omega]
  · apply (prefix_bound (range 4) target step s (showAt firstOnly) (fun _ => ())
      (show 3 ≤ 3 by decide) ?_).trans (by decide)
    intro a b _ xs _
    cases xs <;> simp [showAt, firstOnly, target]

end Research.PromptedSequence
