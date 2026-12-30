module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# World, category order and requested name

There are exactly eight observations for one ordered pair of names.
The native value is the logit for digit 1 minus the logit for digit 2 at
the first decision. No other output ports are changed or suppressed.
-/

namespace NERVA.Token.OutputInteraction
noncomputable section

abbrev Panel := Bool → Bool → Bool → ℝ

/-- false denotes world 12, the first ordering or the left reference. -/
def delta (z : Panel) (c q : Bool) := z false c q - z true c q

def score (z : Panel) : ℝ :=
  (delta z false false - delta z false true - delta z true false + delta z true true) / 8

/-- A sum of arbitrary terms, each of which can depend on at most two of the factors. -/
def LowerOrder (z : Panel) : Prop :=
  ∃ a b d : Bool → Bool → ℝ, ∀ w c q, z w c q = a w c + b w q + d c q

theorem zero_iff (z : Panel) : score z = 0 ↔ LowerOrder z := by
  constructor
  · intro h
    refine ⟨fun w c => z w c false,
      fun w q => z w false q - z w false false,
      fun c q => z false c q - z false c false - z false false q + z false false false, ?_⟩
    unfold score delta at h
    intro w c q
    cases w <;> cases c <;> cases q <;> linarith
  · rintro ⟨a,b,d,h⟩
    simp only [score, delta, h]
    ring

def sign (x : Bool) : ℝ := if x then -1 else 1

/-- Remove the alternating component. -/
def fit (z : Panel) : Panel := fun w c q =>
  z w c q - score z * sign w * sign c * sign q

theorem fit_lower_order (z : Panel) : LowerOrder (fit z) := by
  rw [← zero_iff]
  simp [fit, score, delta, sign]
  ring

theorem pointwise_error (z : Panel) (w c q : Bool) :
    |z w c q - fit z w c q| = |score z| := by
  cases w <;> cases c <;> cases q <;> simp [fit, sign]

/-- Every approximation by lower-order effects must incur at least this much
    maximum absolute error, and the bound is attained simultaneously at all eight entries. -/
theorem sharp (z : Panel) (ε : ℝ) :
    (∃ g : Panel, LowerOrder g ∧ ∀ w c q, |z w c q - g w c q| ≤ ε) ↔ |score z| ≤ ε := by
  constructor
  · rintro ⟨g, hg, close⟩
    have zero := (zero_iff g).mpr hg
    have e000 := abs_le.mp (close false false false)
    have e001 := abs_le.mp (close false false true)
    have e010 := abs_le.mp (close false true false)
    have e011 := abs_le.mp (close false true true)
    have e100 := abs_le.mp (close true false false)
    have e101 := abs_le.mp (close true false true)
    have e110 := abs_le.mp (close true true false)
    have e111 := abs_le.mp (close true true true)
    unfold score delta at zero ⊢
    apply abs_le.mpr
    constructor <;> linarith
  · intro h
    exact ⟨fit z, fit_lower_order z, fun w c q => by rwa [pointwise_error]⟩

/-- Requiring all four switches is stronger than checking a positive average. -/
theorem consistent (z : Panel) (t : ℝ)
    (a : t < delta z false false) (b : delta z false true < -t)
    (c : delta z true false < -t) (d : t < delta z true true) :
    t / 2 < score z := by
  unfold score
  linarith

/-- A common shift of digit preference does not affect the interaction. -/
theorem common_shift (z : Panel) (s : ℝ) : score (fun w c q => z w c q + s) = score z := by
  unfold score delta
  ring

end
end NERVA.Token.OutputInteraction
