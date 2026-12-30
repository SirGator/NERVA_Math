module

public import Mathlib.Logic.Relation
public import NERVA.Dynamics.InstructionChoice

/-!
# Recoverability of combinations of two known cues

Model the desired choice of slot by disagreement of two binary features.
An edge denotes a *practiced combination*, not a neural connection.
The factorization is a hypothesis about a family of answers. No result
below assumes that neural training must achieve it.
-/

@[expose] public section
namespace NERVA.Dynamics.RuleCombinations

open Relation

variable {α : Type*}

def choice (f : α → Bool) (x y : α) : Bool := f x != f y

def agrees (seen : α → α → Prop) (f g : α → Bool) : Prop :=
  ∀ x y, seen x y → choice f x y = choice g x y

private theorem phase (a b c d : Bool) :
    ((a != b) = (c != d)) ↔ ((a != c) = (b != d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Two descriptions that give the same training answers can differ only
by flipping all feature labels together in each connected component. -/
theorem agrees_iff {seen : α → α → Prop} {f g : α → Bool} :
    agrees seen f g ↔ ∀ x y, EqvGen seen x y → (f x != g x) = (f y != g y) := by
  constructor
  · intro h x y path
    induction path with
    | rel a b e => exact (phase _ _ _ _).mp (h a b e)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  · intro h x y e
    exact (phase _ _ _ _).mpr (h x y (.rel _ _ e))

/-- The factorized answer at a new combination is determined exactly
when its endpoints are connected by training examples, in either direction. -/
theorem determined_iff (seen : α → α → Prop) (f : α → Bool) (x y : α) :
    (∀ g, agrees seen f g → choice f x y = choice g x y) ↔ EqvGen seen x y := by
  classical
  constructor
  · intro fixes
    by_contra outside
    let g (i : α) := if EqvGen seen x i then !(f i) else f i
    have same : agrees seen f g := by
      intro i j e
      have related : EqvGen seen x i ↔ EqvGen seen x j := by
        have ij := EqvGen.rel i j e
        exact ⟨fun p => .trans _ _ _ p ij, fun p => .trans _ _ _ p (.symm _ _ ij)⟩
      unfold choice g
      rw [related]
      by_cases h : EqvGen seen x j <;> simp [h]
    have flip := (phase _ _ _ _).mp (fixes g same)
    simp [g, EqvGen.refl x, outside] at flip
  · intro path g h
    exact (phase _ _ _ _).mpr (agrees_iff.mp h x y path)

/-- Four verbs and four position words, with two partners each. -/
def practiced (v k : Fin 4) : Bool :=
  k.val == v.val || k.val == (v.val + 1) % 4

theorem three_practiced_corners (v k : Fin 4) (missing : practiced v k = false) :
    ∃ u j, practiced v j = true ∧ practiced u j = true ∧ practiced u k = true := by
  revert missing v k
  decide

private theorem rectangle (a b c d : Bool) :
    (a != d) = (((a != b) != (c != b)) != (c != d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- If two systems each factorize into two binary cues, equal choices
on the eight practiced prompts suffice for equality on all sixteen. -/
theorem complete (v k u j : Fin 4 → Bool)
    (h : ∀ a b, practiced a b = true → (v a != k b) = (u a != j b))
    (a b : Fin 4) : (v a != k b) = (u a != j b) := by
  cases e : practiced a b with
  | true => exact h a b e
  | false =>
    obtain ⟨c, d, ad, cd, cb⟩ := three_practiced_corners a b e
    rw [rectangle (v a) (k d) (v c) (k b), h a d ad, h c d cd, h c b cb]
    exact (rectangle (u a) (j d) (u c) (j b)).symm

noncomputable section

/-- Signed evidence in favor of a desired slot, for instance the difference
of two output probabilities on one fixed ordered content pair. -/
def signed (slot : Bool) (z : ℝ) : ℝ := if slot then -z else z

private theorem oriented (a b c d : Bool) (x y z : ℝ) :
    signed (a != d) (x*y*z) = signed (a != b) x * signed (c != b) y * signed (c != d) z := by
  rw [rectangle a b c d]
  generalize (a != b) = i
  generalize (c != b) = j
  generalize (c != d) = k
  cases i <;> cases j <;> cases k <;> simp [signed]

/-- Scores x, y, z come from three practiced corners. Sufficient transfer
requires a bound on the fourth score's departure from their signed product.
This extra premise does not follow from the three training margins. -/
theorem transfer_bound (a b c d : Bool) (x y z t m δ : ℝ) (hm : 0 ≤ m)
    (hx : m ≤ signed (a != b) x) (hy : m ≤ signed (c != b) y)
    (hz : m ≤ signed (c != d) z) (residual : |t - x*y*z| ≤ δ) :
    m^3 - δ ≤ signed (a != d) t := by
  have product : m^3 ≤ signed (a != d) (x*y*z) := by
    rw [oriented a b c d, pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul hx hy hm (hm.trans hx)) hz hm
      (mul_nonneg (hm.trans hx) (hm.trans hy))
  obtain ⟨lower, upper⟩ := abs_le.mp residual
  unfold signed at product ⊢
  by_cases h : (a != d) = true
  · rw [ite_eq_left h] at product ⊢
    linarith
  · rw [ite_eq_right h] at product ⊢
    linarith

end
end NERVA.Dynamics.RuleCombinations
