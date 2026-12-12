import Mathlib.Data.Finset.Card

/-! E8. Passive checks for one run and one identified teacher message.

An auditor supplies pixel evidence separately for each input frame. A
capture used again later counts where it enters the decision, irrespective
of its original file or send time. Availability is necessary for attributing
a reaction, and alone proves neither neural use nor causation.

Blind probes carry no teacher input. One row pairs the one-mark and
two-mark tests for a particular rendering and repetition. Each arm is
restarted from its specified checkpoint, including any pending motor copy.
The row identifiers, labels and tests below belong to the auditor.
-/
namespace Research.EchoFeedback

section Visibility

inductive Evidence | absent | visible | unknown
inductive Field | before | after deriving DecidableEq
inductive Finding | clear | first (field : Field) | uncertain deriving DecidableEq

structure Row where
  before : Evidence
  after : Evidence
  inputStart : ℕ
  inputEnd : ℕ
  seen : ℕ
  decided : ℕ
  ordered : inputStart ≤ inputEnd ∧ inputEnd ≤ seen ∧ seen ≤ decided

def frameTime (r : Row) : Field → ℕ
  | .before => r.inputStart
  | .after => r.inputEnd

def evidence (r : Row) : Field → Evidence
  | .before => r.before
  | .after => r.after

def inspect (r : Row) : Finding :=
  match r.before, r.after with
  | .visible, _ => .first .before
  | .absent, .visible => .first .after
  | .absent, .absent => .clear
  | _, _ => .uncertain

/-- Zero-based journal index. The displayed window number is index + 1.
An earlier ambiguous input prevents a claim of first visibility. -/
def locate : List Row → Option (ℕ × Field)
  | [] => none
  | r :: rs =>
    match inspect r with
    | .clear => (locate rs).map fun p => (p.1 + 1, p.2)
    | .first f => some (0, f)
    | .uncertain => none

theorem locate_iff (rows : List Row) (i : ℕ) (f : Field) :
    locate rows = some (i, f) ↔
      (∀ r ∈ rows.take i, inspect r = .clear) ∧
        rows[i]?.map inspect = some (.first f) := by
  induction rows generalizing i with
  | nil => simp [locate]
  | cons r rs ih =>
    cases i <;> cases h : inspect r <;> simp [locate, h]
    cases hp : locate rs <;> simp_all
    exact ih _

theorem visible_input {rows : List Row} {i : ℕ} {f : Field}
    (found : locate rows = some (i, f)) :
    ∃ r, rows[i]? = some r ∧ evidence r f = .visible ∧
      (f = .after → r.before = .absent) ∧ frameTime r f ≤ r.decided := by
  obtain ⟨r, hr, hit⟩ := Option.map_eq_some_iff.mp ((locate_iff _ _ _).mp found).2
  refine ⟨r, hr, ?_⟩
  have times := r.ordered
  cases hb : r.before <;> cases ha : r.after <;> cases f <;>
    simp [inspect, hb, ha, evidence, frameTime] at hit ⊢ <;> omega

/-- Eligibility uses the index of the actual choice. A later key release
or acknowledgement cannot move a decision to a different input pair. -/
def eligible (rows : List Row) (choice : ℕ) :=
  ∃ i f, locate rows = some (i, f) ∧ i ≤ choice

theorem no_prior_credit {rows : List Row} {i choice : ℕ} {f : Field}
    (found : locate rows = some (i, f)) (early : choice < i) : ¬eligible rows choice := by
  rintro ⟨j, g, h, late⟩
  rw [found] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact early.not_ge late

def delayCheck (ack : Option ℕ) (t : ℕ) :=
  ack.map fun received => decide (received + 100000 ≤ t)

-- Same host times and acknowledgement. Only the second row in the
-- first record provides visible input. The second record is ambiguous.
def sample (a b : Evidence) : Row := ⟨a, b, 100010, 100020, 100030, 100040, by decide⟩

example :
    let r := sample .absent .absent
    let s : Row := ⟨.absent, .visible, 100050, 100060, 100070, 100080, by decide⟩
    delayCheck (some 10) (frameTime r .after) = some true ∧
    delayCheck none (frameTime s .after) = none ∧
    locate [r, s] = some (1, .after) ∧
    locate [sample .unknown .absent, s] = none ∧
    locate [sample .visible .visible] = some (0, .before) := by decide

end Visibility

section Blind
open Finset

inductive Key | a | d deriving DecidableEq

structure Pair (α : Type) where
  one : α
  two : α

abbrev Reply := Pair (Option Key)

variable {Trial View : Type} [DecidableEq Trial]

def passed (rows : Finset Trial) (answer : Trial → Reply) :=
  rows.filter fun i => (answer i).one = some .a ∧ (answer i).two = some .d

/-- Same trial IDs, including repeats. Gains and losses can coexist.
A gain after further practice is not evidence of an earlier success. -/
theorem accounting (rows : Finset Trial) (old fresh : Trial → Reply) :
    let p := passed rows old
    let q := passed rows fresh
    #(p ∩ q) + #(p \ q) = #p ∧ #(p ∩ q) + #(q \ p) = #q ∧
      #q + #(p \ q) = #p + #(q \ p) := by
  intro p q
  have before := card_inter_add_card_sdiff p q
  have after := card_inter_add_card_sdiff q p
  rw [inter_comm] at after
  exact ⟨before, after, by omega⟩

/-- Strict improvement without forgetting on the paired sample. -/
theorem revision (rows : Finset Trial) (old fresh : Trial → Reply) :
    let p := passed rows old
    let q := passed rows fresh
    p ⊂ q ↔ #(p \ q) = 0 ∧ 0 < #(q \ p) := by
  intro p q
  rw [ssubset_def, card_eq_zero, card_pos, nonempty_iff_ne_empty, ne_eq,
    sdiff_eq_empty_iff_subset, sdiff_eq_empty_iff_subset]

omit [DecidableEq Trial] in
/-- A common blind readout must separate one from two even across shapes
and repetitions. A view includes all effective information at the decision.
The converse is an existence result and supplies no learning procedure. -/
theorem transfer_iff [DecidableEq View] (rows : Finset Trial) (see : Trial → Pair View) :
    (∃ read : View → Option Key,
      passed rows (fun i => ⟨read (see i).one, read (see i).two⟩) = rows) ↔
    Disjoint (rows.image fun i => (see i).one) (rows.image fun i => (see i).two) := by
  rw [disjoint_left]
  constructor
  · rintro ⟨read, full⟩ v left right
    obtain ⟨i, hi, rfl⟩ := mem_image.mp left
    obtain ⟨j, hj, eq⟩ := mem_image.mp right
    rw [← full] at hi hj
    have one : read (see i).one = some .a := (mem_filter.mp hi).2.1
    have two : read (see j).two = some .d := (mem_filter.mp hj).2.2
    rw [eq, one] at two
    contradiction
  · intro separated
    refine ⟨fun v => if v ∈ rows.image (fun i => (see i).one) then some .a else some .d, ?_⟩
    apply filter_eq_self.mpr
    intro i hi
    have no := fun h => separated h (mem_image_of_mem (fun j => (see j).two) hi)
    exact ⟨ite_eq_left (mem_image_of_mem (fun j => (see j).one) hi), ite_eq_right no⟩

-- Equal total scores, no retained pair.
def passAt (chosen : ℕ) (i : ℕ) : Reply :=
  if i = chosen then ⟨some .a, some .d⟩ else ⟨some .a, none⟩

example :
    let p := passed (range 2) (passAt 0)
    let q := passed (range 2) (passAt 1)
    #p = 1 ∧ #q = 1 ∧ #(p ∩ q) = 0 := by decide

-- Each rendering separates its own two inputs. The held-out rendering
-- reverses them, so no common decoder succeeds on both renderings.
def swapped (i : ℕ) : Pair Bool := if i = 0 then ⟨false, true⟩ else ⟨true, false⟩

example : ¬ ∃ read : Bool → Option Key,
    passed (range 2) (fun i => ⟨read (swapped i).one, read (swapped i).two⟩) = range 2 := by
  rw [transfer_iff]
  decide

end Blind
end Research.EchoFeedback
