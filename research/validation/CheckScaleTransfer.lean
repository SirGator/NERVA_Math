import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-! H101: exact six-slot scores. A slot is one delivered a (some false),
d (some true) or a genuine rest (none). Every slot counts, including
silence and actions after the first four taps. These are external scores.
The two tests restart the same checkpoint and need not be independent. -/
namespace Research.ScaleTransfer

abbrev Slot := Option Bool
abbrev Six := Slot × Slot × Slot × Slot × Slot × Slot

def slots (s : Six) : List Slot :=
  [s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2]

def taps (xs : List Slot) := xs.count (some false) + xs.count (some true)

def equal (xs : List Slot) : Prop :=
  xs.count (some false) = 2 ∧ xs.count (some true) = 2

def same (xs : List Slot) : Prop :=
  (xs.count (some false) = 4 ∧ xs.count (some true) = 0) ∨
  (xs.count (some false) = 0 ∧ xs.count (some true) = 4)

instance (xs : List Slot) : Decidable (equal xs) := by unfold equal; infer_instance
instance (xs : List Slot) : Decidable (same xs) := by unfold same; infer_instance

open Finset

/-- Only under independent uniform a/d/rest sampling are all 729 paths
equally likely. There are 240 paths with four taps. The two conditional
success rates among those paths are 90/240 and 30/240. -/
theorem six_slot_counts :
    Fintype.card Six = 729 ∧
    #(univ.filter fun s : Six => taps (slots s) = 4) = 240 ∧
    #(univ.filter fun s : Six => equal (slots s)) = 90 ∧
    #(univ.filter fun s : Six => same (slots s)) = 30 := by decide +kernel

/-- Count unequal positions, charging unpaired suffixes as differences. -/
def differences : List Slot → List Slot → ℕ
  | [], ys => ys.length
  | _::xs, [] => xs.length + 1
  | x::xs, y::ys => (if x = y then 0 else 1) + differences xs ys

theorem count_bound (k : Slot) (xs ys : List Slot) :
    xs.count k ≤ ys.count k + differences xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simpa [differences] using List.count_le_length (a := k) (l := x::xs)
    | cons y ys =>
      have bound := ih ys
      simp only [List.count_cons, differences, beq_iff_eq]
      grind

/-- Different actions are necessary even if all other details of the
coupled experiments differ. A single changed window cannot suffice. -/
theorem two_changes {xs ys : List Slot} (left : equal xs) (right : same ys) :
    2 ≤ differences xs ys := by
  have a := count_bound (some false) xs ys
  have d := count_bound (some true) xs ys
  unfold equal at left
  unfold same at right
  omega

theorem identical_budget (xs ys : List Slot)
    (counts : ∀ k : Bool, xs.count (some k) = ys.count (some k)) :
    (if equal xs then 1 else 0 : ℕ) + (if same ys then 1 else 0) ≤ 1 := by
  have a := counts false
  have d := counts true
  unfold equal same
  grind

theorem disjoint (xs : List Slot) : ¬ (equal xs ∧ same xs) := by
  have bound := identical_budget xs xs (fun _ => rfl)
  rintro ⟨left, right⟩
  simp [left, right] at bound

-- Sharp at two changed positions.
example : let x : List Slot := [none, some false, some false, some true, some true, none]
    let y : List Slot := [none, some false, some false, some false, some false, none]
    equal x ∧ same y ∧ differences x y = 2 := by decide

-- Two changed slots can also just move a rest. The second goal fails.
example : let x : List Slot := [none, some false, some false, some true, some true, none]
    let y : List Slot := [some false, none, some false, some true, some true, none]
    equal x ∧ ¬ same y ∧ differences x y = 2 := by decide

/-- Direct unmodified typing in a blank focused field, without completion,
macros, cursor tricks or pre-existing text. No time horizon restriction. -/
def typed (xs : List Slot) := xs.filterMap fun v =>
  v.map fun d => if d then 'd' else 'a'

theorem alphabet (xs : List Slot) (c : Char) (h : c ∈ typed xs) :
    c = 'a' ∨ c = 'd' := by
  obtain ⟨v, _, h⟩ := List.mem_filterMap.mp h
  rcases v with _ | (_ | _) <;> simp at h <;> simp [← h]

theorem command_limit (xs : List Slot) :
    typed xs ≠ ['l','s'] ∧ typed xs ≠ ['p','w','d'] := by
  constructor
  · intro eq
    have := alphabet xs 'l' (by simp [eq])
    revert this
    decide
  · intro eq
    have := alphabet xs 'p' (by simp [eq])
    revert this
    decide

/-- Sufficient input to a resting, non-refractory motor cell at unit
threshold, each arrival contributing exactly 3/40 in the idealised
arithmetic. All simultaneous excitatory arrivals add before reset. -/
theorem motor_threshold (n : ℕ) : 40 ≤ 3*n ↔ 14 ≤ n := by omega

def crossings (arrivals : Fin 4 → ℕ) (i : Fin 4) : Bool :=
  decide (40 ≤ 3 * arrivals i)

/-- A 10 ms interval exceeds the 5 ms refractory period. Under the
rest/reset assumption in motor_threshold both signatures are full and
identical, irrespective of how much either input exceeds threshold.
An equal count with the same first spike yields no key in this protocol.
No claim that weak input implies silence when voltage can accumulate. -/
theorem simultaneous_saturation (a d : Fin 4 → ℕ)
    (h : ∀ i, 14 ≤ a i ∧ 14 ≤ d i) :
    crossings a = (fun _ => true) ∧ crossings d = (fun _ => true) := by
  constructor
  · funext i
    exact decide_eq_true ((motor_threshold _).2 (h i).1)
  · funext i
    exact decide_eq_true ((motor_threshold _).2 (h i).2)

end Research.ScaleTransfer
