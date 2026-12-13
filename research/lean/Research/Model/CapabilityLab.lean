module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

public section

/-! What increasing a deterministic system's size can change when its input
code or the order of its interactions is constrained. -/
namespace Research.CapabilityLab

section Sensors
variable {X C Y S : Type}

theorem same_input (encode : X → C) (f : C → Y) {x y : X}
    (h : encode x = encode y) : f (encode x) = f (encode y) :=
  congrArg f h

/-- State includes all persistent synapses and can have any size. -/
def run (step : S → C → S) (start : S) (xs : List C) := xs.foldl step start

theorem same_history (encode : X → C) (step : S → C → S) (read : S → Y)
    {a b : S} {xs ys : List X} (init : a = b) (same : xs.map encode = ys.map encode) :
    read (run step a (xs.map encode)) = read (run step b (ys.map encode)) := by
  rw [same, init]

theorem separated_or_wrong (encode : X → C) (step : S → C → S) (read : S → Y)
    (start : S) {xs ys : List X} {p q : Y} (different : p ≠ q)
    (left : read (run step start (xs.map encode)) = p)
    (right : read (run step start (ys.map encode)) = q) :
    xs.map encode ≠ ys.map encode := by
  intro same
  apply different
  exact left.symm.trans ((same_history encode step read rfl same).trans right)

theorem factorization [Nonempty Y] (encode : X → C) (target : X → Y) :
    (∃ f : C → Y, ∀ x, f (encode x) = target x) ↔
      ∀ x y, encode x = encode y → target x = target y := by
  classical
  constructor
  · rintro ⟨f, realizable⟩ x y h
    rw [← realizable x, ← realizable y, h]
  · intro h
    let f : C → Y := fun c =>
      if e : ∃ x, encode x = c then target e.choose else Classical.arbitrary Y
    refine ⟨f, fun x => ?_⟩
    have e : ∃ y, encode y = encode x := ⟨x, rfl⟩
    simp only [f, dite_eq_left e]
    exact h _ _ e.choose_spec

end Sensors

def hit (answer target : Bool) : ℕ := if answer = target then 1 else 0

theorem opposite (a y : Bool) : hit a y + hit a (!y) = 1 := by
  cases a <;> cases y <;> decide

theorem paired_total {I : Type} (s : Finset I) (a y : I → Bool) :
    ∑ i ∈ s, (hit (a i) (y i) + hit (a i) (!(y i))) = s.card := by
  simp [opposite]

def above (v : ℚ) : Bool := decide (0 < v)

def hits (a b c d : Bool) (y : Bool) :=
  hit a y + hit b (!y) + hit c (!y) + hit d y

theorem three_max {a b c d : ℚ} (balance : a + d = b + c) (y : Bool) :
    hits (above a) (above b) (above c) (above d) y ≤ 3 := by
  cases y <;> unfold hits hit above <;> simp only [Bool.not_false, Bool.not_true,
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt] <;> split_ifs <;>
      first | decide | exfalso; linarith

/-- Covers any number of separate feature contributions to a linear margin. -/
theorem additive_bound {X Y : Type} (left : X → ℚ) (right : Y → ℚ)
    (a b : X) (c d : Y) (y : Bool) :
    let f := fun x z => above (left x + right z)
    hits (f a c) (f a d) (f b c) (f b d) y ≤ 3 := by
  apply three_max
  linarith

theorem tight : hits (above 1) (above 0) (above 0) (above (-1)) true = 3 := by
  decide

/-- A separate coincident feature per combination can represent either orientation. -/
theorem lookup (target : Bool → Bool → Bool) (a b : Bool) :
    let weight := fun x y => if target x y then (1:ℚ) else -1
    above (weight a b) = target a b := by
  dsimp only
  cases target a b <;> decide

end Research.CapabilityLab
