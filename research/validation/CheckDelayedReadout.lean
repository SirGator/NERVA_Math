import Std

/-!
Matched screen interventions for a delayed physical readout. Each quartet
holds the starting state, RNG and schedule fixed. The evaluator crosses a
target change with a target-preserving change (cursor, clock or position).
The two Boolean indices name *recordings*. Neither index is a learner input.

Time is a zero-based window. Use the same predeclared window on all four
recordings. A match here concerns the exact window only. Earlier keys may
still invalidate an actual task. A causal interpretation requires the
matching and target-preservation assumptions to hold in the experiment.
-/
namespace Research.DelayedReadout

abbrev Traces (R : Type) := Bool → Bool → Nat → R
abbrev Keys (K : Type) := Traces (Option K)

variable {K R : Type} (goal : Bool → K) (keys : Keys K) (t : Nat)

/-- Neither abstention nor a different physical key earns a hit. -/
def Correct (view : Bool) := ∀ target, keys target view t = some (goal target)

/-- Joint success on the baseline and held-out rendering of both targets. -/
def Joint := ∀ view, Correct goal keys t view

/-- A target-dependent motor difference strictly before the chosen window. -/
def Earlier (motor : Traces R) (window : Nat) (view : Bool) :=
  ∃ i < window, motor false view i ≠ motor true view i

/-- Each target produces the same physical response in the two views. -/
def Stable := ∀ target, keys target false t = keys target true t

theorem joint_iff : Joint goal keys t ↔ Correct goal keys t false ∧ Stable keys t := by
  constructor
  · intro good
    exact ⟨good false, fun x => (good false x).trans (good true x).symm⟩
  · rintro ⟨base, stable⟩ view target
    cases view with
    | false => exact base target
    | true => exact (stable target).symm.trans (base target)

def decode (read : R → Option K) (motor : Traces R) : Keys K :=
  fun x view i => read (motor x view i)

/-- A fixed decoder requires a *current* contrast in each view. If it has
memory, include the accessible memory in R. No strict earlier contrast is
required. Identical motor states across views are not required either. -/
theorem current_contrast (different : goal false ≠ goal true)
    (read : R → Option K) (motor : Traces R)
    (good : Joint goal (decode read motor) t) (v : Bool) :
    motor false v t ≠ motor true v t := by
  intro eq
  exact different (Option.some.inj
    ((good v false).symm.trans ((congrArg read eq).trans (good v true))))

section Counts
variable [DecidableEq K]

def hit (x v : Bool) := if keys x v t = some (goal x) then 1 else 0
def hits := hit goal keys t false false + hit goal keys t true false +
            hit goal keys t false true + hit goal keys t true true

def change (x : Bool) := if keys x false t = keys x true t then 0 else 1
def collision (v : Bool) := if keys false v t = keys true v t then 1 else 0
def instability := change keys t false + change keys t true
def collisions := collision keys t false + collision keys t true

theorem all_four : hits goal keys t = 4 ↔ Joint goal keys t := by
  simp only [hits, hit, Joint, Correct, Bool.forall_bool]
  split <;> split <;> split <;> split <;> simp_all

theorem across_views (x : Bool) :
    hit goal keys t x false + hit goal keys t x true + change keys t x ≤ 2 := by
  unfold hit change
  split <;> split <;> split <;> first | decide | grind

theorem across_targets (different : goal false ≠ goal true) (v : Bool) :
    hit goal keys t false v + hit goal keys t true v + collision keys t v ≤ 2 := by
  unfold hit collision
  split <;> split <;> split <;> first | decide | grind

/-- Correctness on the baseline and stability fix the held-out score exactly.
The migration from a previously correct key to silence also counts as drift. -/
theorem transfer_count (base : Correct goal keys t false) :
    hits goal keys t + instability keys t = 4 := by
  have perTarget (x : Bool) : hit goal keys t x true + change keys t x = 1 := by
    unfold hit change
    rw [base x]
    by_cases h : keys x true t = some (goal x)
    · simp [h]
    · simp [h, Ne.symm h]
  have first := perTarget false
  have second := perTarget true
  have perfect (x : Bool) : hit goal keys t x false = 1 := by simp [hit, base x]
  unfold hits instability
  rw [perfect false, perfect true]
  omega

/-- U counts targets unstable under the view change. C counts views that
collapse the targets. H + max(U,C) ≤ 4. Adding both penalties would double
charge a single wrong key. The controls below attain the bound. -/
theorem quartet_bound (different : goal false ≠ goal true) :
    hits goal keys t + max (instability keys t) (collisions keys t) ≤ 4 := by
  have u := across_views goal keys t false
  have v := across_views goal keys t true
  have a := across_targets goal keys t different false
  have b := across_targets goal keys t different true
  unfold hits instability collisions
  omega

/-- Distinguish a count of correct individual trials from the number of
fully correct quartets. The sum retains multiplicity across seeds. -/
def full (batch : List (Keys K)) := batch.countP fun m => hits goal m t == 4

theorem batch_bounds (batch : List (Keys K)) :
    let h := (batch.map fun m => hits goal m t).sum
    4 * full goal t batch ≤ h ∧ h ≤ 3 * batch.length + full goal t batch := by
  unfold full
  induction batch with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons,
      beq_iff_eq]
    have cap : hits goal m t ≤ 4 := by
      unfold hits hit
      split <;> split <;> split <;> split <;> decide
    split <;> omega
end Counts

namespace Control
-- Synthetic recordings for the mathematical tests only.
def pulse (d : Nat) : Keys Bool :=
  fun x _ i => if i = d then some x else none

/-- Any delay, including zero, is consistent with perfect accuracy and
identical motor outputs at every earlier window. One step later the
historical difference survives as evidence but exact-window accuracy is zero. -/
theorem arbitrary_delay (d : Nat) :
    Joint id (pulse d) d ∧ (∀ v, ¬ Earlier (pulse d) d v) ∧
    (∀ v, Earlier (pulse d) (d + 1) v) ∧ hits id (pulse d) (d + 1) = 0 := by
  refine ⟨fun _ _ => by simp [pulse], ?_, ?_, ?_⟩
  · rintro v ⟨i, hi, diff⟩
    exact diff (by simp [pulse, Nat.ne_of_lt hi])
  · exact fun _ => ⟨d, Nat.lt_succ_self d, by simp [pulse]⟩
  · simp [hits, hit, pulse]

-- The raw motor population can distinguish every target forever while a
-- decoder reading the wrong component collapses all of them to silence.
def raw : Traces (Bool × Option Bool) := fun x _ _ => (x, none)

theorem lost_at_readout (n : Nat) :
    (∀ v, Earlier raw (n + 1) v) ∧ hits id (decode Prod.snd raw) (n + 1) = 0 :=
  ⟨fun _ => ⟨0, Nat.zero_lt_succ _, by simp [raw]⟩, rfl⟩

-- Baseline and shifted view are each perfect somewhere, never together.
def stagger : Keys Bool := fun x v i => pulse v.toNat x v i

theorem incompatible_times :
    (∀ v, ∃ t, Correct id stagger t v) ∧ ¬∃ t, Joint id stagger t := by
  constructor
  · exact fun v => ⟨v.toNat, fun _ => by simp [stagger, pulse]⟩
  · rintro ⟨i, good⟩
    have a := good false false
    have b := good true false
    by_cases h : i = 0
    · simp [stagger, pulse, h] at b
    · simp [stagger, pulse, h] at a

-- Two candidate assignments of physical keys to screens. The recorded
-- outputs do not change between them. Only the evaluator knows the assignment.
def mapping (swap x : Bool) := if swap then !x else x
def alternation : Keys Bool := fun x _ i => some (mapping (i != 0) x)

/-- A retrospective optimum of 4/4 for each assignment coexists with 0/4
in one assignment for *every* common label-blind release rule. Even seeing
the complete trace cannot help if the assignment is truly hidden. -/
theorem hindsight (release : Keys Bool → Nat) :
    (∀ swap, ∃ i, Joint (mapping swap) alternation i) ∧
    ∃ swap, hits (mapping swap) alternation (release alternation) = 0 := by
  constructor
  · intro swap
    cases swap
    · exact ⟨0, fun _ _ => rfl⟩
    · exact ⟨1, fun _ _ => rfl⟩
  · by_cases h : release alternation = 0
    · exact ⟨true, by rw [h]; decide⟩
    · exact ⟨false, by simp [hits, hit, alternation, mapping, h]⟩

def oneError : Keys Bool := fun x v _ => some (x && !v)

-- H, U, C. Equality at each possible penalty size. The middle example
-- rules out replacing max(U,C) by U+C.
example : hits id (pulse 0) 0 = 4 ∧ instability (pulse 0) 0 = 0 ∧
    collisions (pulse 0) 0 = 0 := by decide
example : hits id oneError 0 = 3 ∧ instability oneError 0 = 1 ∧
    collisions oneError 0 = 1 := by decide
example : hits id stagger 0 = 2 ∧ instability stagger 0 = 2 ∧
    collisions stagger 0 = 1 := by decide
-- A cursor-only responder looks perfect if the two tested screens always
-- pair the first target with one position and the second with the other.
def cursor : Keys Bool := fun _ v _ => some v

example : (∀ x, cursor x x 0 = some x) ∧ hits id cursor 0 = 2 ∧
    instability cursor 0 = 2 ∧ collisions cursor 0 = 2 := by decide

-- Stable and separated physical actions can still have reversed meanings.
example : hits id alternation 1 = 0 ∧ instability alternation 1 = 0 ∧
    collisions alternation 1 = 0 := by decide
end Control

end Research.DelayedReadout
