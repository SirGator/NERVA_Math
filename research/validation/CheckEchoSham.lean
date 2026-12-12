import Std

/-! E9e exploratory control. See NERVA_Modell/research/echo/{E9e-sham.md,repeat_sham.py}.
Each of the 26 circuits supplies its own fixed P history. A frame below
specifies the external displays in one scheduled window. The image of
the learner's own action remains part of its individual evolution.
-/
namespace Research.EchoSham

inductive Cue | trailing | both | leading deriving DecidableEq
inductive Key | a | d deriving DecidableEq
inductive Letter | p | q deriving DecidableEq
structure Frame where
  cue : Cue
  demo : Option Key
  mark : Option Letter
  deriving DecidableEq

def flip : Letter → Letter | .p => .q | .q => .p

/-- Count only marked positions. An unmarked window preserves the phase. -/
def paint (start : Option Letter) (index : Nat) (f : Frame) : Frame :=
  { f with mark := if f.mark.isSome then
        if index % 2 = 0 then start else start.map flip
      else none }

def replay (start : Option Letter) (index : Nat) : List Frame → List Frame
  | [] => []
  | f :: fs => paint start index f ::
      replay start (if f.mark.isSome then index+1 else index) fs

def marked (xs : List Frame) := xs.countP fun f => f.mark.isSome

theorem position (start : Option Letter) (before after : List Frame) (f : Frame)
    (index : Nat) :
    (replay start index (before ++ f :: after))[before.length]? =
      some (paint start (index + marked before) f) := by
  induction before generalizing index with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.cons_append, List.length_cons, replay, List.getElem?_cons_succ, ih]
    unfold marked
    cases h : g.mark <;> simp [h,Nat.add_assoc,Nat.add_comm]

theorem same_lesson (start : Option Letter) (xs : List Frame) (index : Nat) :
    (replay start index xs).map (fun f => (f.cue,f.demo)) = xs.map (fun f => (f.cue,f.demo)) ∧
    (replay start index xs).length = xs.length := by
  induction xs generalizing index with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨a,b⟩ := ih (if f.mark.isSome then index+1 else index)
    simp only [replay,List.map_cons,List.length_cons,a,b]
    exact ⟨rfl,True.intro⟩

/-- Each marked position receives p and q exactly once across PQ and QP.
The blank sequence has no letters. -/
theorem balanced (f : Frame) (index : Nat) :
    let a := (paint (some .p) index f).mark
    let b := (paint (some .q) index f).mark
    (paint none index f).mark = none ∧
    a.isSome = f.mark.isSome ∧ b.isSome = f.mark.isSome ∧
    (f.mark.isSome → (a = some .p ∧ b = some .q) ∨ (a = some .q ∧ b = some .p)) := by
  by_cases even : index % 2 = 0 <;> cases h : f.mark <;> simp [paint,h,even,flip]

def changed : List Frame → List Frame → Nat
  | x :: xs, y :: ys => (if x.mark = y.mark then 0 else 1) + changed xs ys
  | _, _ => 0

/-- In particular, a count of zero substitutions in one alternating
sequence forces the other to change every recorded P marker. -/
theorem replacements (xs : List Frame) (index : Nat) :
    changed xs (replay (some .p) index xs) + changed xs (replay (some .q) index xs)
      = marked xs ∧ changed xs (replay none index xs) = marked xs := by
  induction xs generalizing index with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨both,empty⟩ := ih (if f.mark.isSome then index+1 else index)
    unfold marked at *
    by_cases even : index % 2 = 0 <;> rcases h : f.mark with _|(_|_) <;>
      simp [replay,paint,h,even,flip,changed] at both empty ⊢ <;> omega

/-- An arbitrary learner can use all of its own previous actions and
outcomes through its state. Its responses cannot change the fixed tape. -/
def observe {S : Type} (step : S → Frame → Option Key × S) (s : S) :
    List Frame → List (Frame × Option Key)
  | [] => []
  | f :: fs =>
    let (answer,next) := step s f
    (f,answer) :: observe step next fs

theorem fixed_tape {S : Type} (step : S → Frame → Option Key × S) (s : S) (xs : List Frame) :
    (observe step s xs).map Prod.fst = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons f fs ih => simp [observe,ih]

/-! Synthetic P histories. In the first history every first attempt
succeeds. In the second, silence triggers one example, the learner
copies it and repeats it correctly. Its dose therefore stays at one.
The latter policy uses only a one-step memory of the demonstration.
-/
def cue (i : Nat) : Cue := match i % 4 with
  | 0 => .trailing | 2 => .leading | _ => .both
def target : Cue → Key | .both => .d | _ => .a
def first (c : Cue) : Frame := ⟨c,none,none⟩
def group (c : Cue) : List Frame :=
  [first c, ⟨c,some (target c),some .q⟩, ⟨c,none,some .p⟩]
def prompts := (List.range 16).flatMap (fun n => group (cue n))
def successes := (List.range 48).map (fun n => first (cue n))

def copyOnce (stored : Option Key) (f : Frame) : Option Key × Option Key :=
  (f.demo.or stored, f.demo)

def truthful (previous : Option Key) : List (Frame × Option Key) → Bool
  | [] => true
  | (f,response) :: rest =>
    let expected := if previous = some (target f.cue) then Letter.p else .q
    (f.mark.isNone || f.mark == some expected) && truthful response rest

theorem cue_history_still_matters :
    successes.length = 48 ∧ prompts.length = 48 ∧
    (replay none 0 successes)[1]? = some (first .both) ∧
    (replay none 0 prompts)[1]? = some ⟨.trailing,some .a,none⟩ := by decide +kernel

/-- QP can match every truthful marker while a learner ignoring all
letters gets every retry right and every unaided first attempt wrong. -/
theorem success_without_codes :
    replay (some .q) 0 prompts = prompts ∧ marked prompts = 32 ∧
    truthful none (observe copyOnce none prompts) = true ∧
    (∀ start ∈ [none,some Letter.p,some Letter.q],
      (observe copyOnce none (replay start 0 prompts)).map Prod.snd =
        (List.range 16).flatMap (fun i => [none,some (target (cue i)),some (target (cue i))])) ∧
    (∀ c : Cue, (copyOnce none (first c)).1 = none) := by
  refine ⟨?_,?_,?_,?_,fun _ => rfl⟩ <;> decide +kernel

end Research.EchoSham
