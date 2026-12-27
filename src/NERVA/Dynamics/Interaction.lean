module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Interaction of two binary changes at a neural output

Four observations form the corners of a rectangle. A difference between
two decisions may change with each factor without the two factors
interacting. The alternating margin cancels both main effects.
-/
@[expose] public section

namespace NERVA.Dynamics.Interaction

noncomputable section

variable {V : Type} (x y u v : V → ℝ) (a b : V)

/-- Response to a query change at the first assignment, less the
response to the same change at the second assignment. -/
def mixed : ℝ := ((x a - x b) - (y a - y b)) - ((u a - u b) - (v a - v b))

/-- The measured interaction ignores additive row and column effects
specific to an output cell and common shifts at each observation. -/
theorem invariant (r s p q : V → ℝ) (c d e f : ℝ) :
    mixed (fun i => x i + r i + p i + c) (fun i => y i + r i + q i + d)
      (fun i => u i + s i + p i + e) (fun i => v i + s i + q i + f) a b =
        mixed x y u v a b := by
  unfold mixed
  ring

/-- All pairwise interactions vanish precisely when each output is
additively separable up to a common offset at the fourth corner.
It is enough to test every output against one fixed reference. -/
theorem zero_iff (ref : V) :
    (∀ i, mixed x y u v i ref = 0) ↔
      ∃ (r s p q : V → ℝ) (c : ℝ), ∀ i,
        x i = r i + p i ∧ y i = r i + q i ∧ u i = s i + p i ∧ v i = s i + q i + c := by
  constructor
  · intro h
    refine ⟨x, u, fun _ => 0, fun i => y i - x i,
      x ref - y ref - u ref + v ref, fun i => ?_⟩
    specialize h i
    unfold mixed at h
    exact ⟨by ring, by ring, by ring, by linarith⟩
  · rintro ⟨r,s,p,q,c,h⟩ i
    obtain ⟨hx,hy,hu,hv⟩ := h i
    obtain ⟨ax,ay,au,av⟩ := h ref
    unfold mixed
    rw [hx,hy,hu,hv,ax,ay,au,av]
    ring

/-- A common margin at all four corners requires four times that
margin in the alternating response. Applies to any two competitors. -/
theorem margin {m : ℝ}
    (hx : m ≤ x a - x b) (hy : m ≤ y b - y a)
    (hu : m ≤ u b - u a) (hv : m ≤ v a - v b) :
    4 * m ≤ mixed x y u v a b := by
  unfold mixed
  linarith

/-! ## Exchange of two components of a live state

Use x, y, u, v for observations on (A,A), (A,B), (B,A), (B,B).
The first component may consist of all cell and release states, the
second of edge traces. The same continuation is applied to every corner.
The natural comparison runs along the diagonal. -/

/-- Mean effect of changing the second component from B to A, holding
the first one fixed at each of its two values. -/
def secondEffect : ℝ := ((x a - x b - (y a - y b)) + (u a - u b - (v a - v b))) / 2

/-- Mean effect of the first component, averaging over the second. -/
def firstEffect : ℝ := secondEffect x u y v a b

/-- The diagonal contrast is exactly the sum of both effects even when
the two components interact. Either effect can have the opposite sign. -/
theorem diagonal :
    firstEffect x y u v a b + secondEffect x y u v a b = (x a - x b) - (v a - v b) := by
  unfold firstEffect secondEffect
  ring

/-- Interaction is twice the departure from the mean at the first state. -/
theorem conditional_second :
    (x a - x b) - (y a - y b) = secondEffect x y u v a b + mixed x y u v a b / 2 ∧
    (u a - u b) - (v a - v b) = secondEffect x y u v a b - mixed x y u v a b / 2 := by
  unfold secondEffect mixed
  constructor <;> ring

/-- The donor wins *both* crossed binary comparisons with margin m
exactly when its effect exceeds the remaining effect by the required
margin and the absolute sum of crossed logit differences. Positive m
gives strict comparisons. Other vocabulary rivals still require checks. -/
theorem exchange_iff (m : ℝ) :
    (m ≤ y b - y a ∧ m ≤ u a - u b) ↔
      2 * m + |(y a - y b) + (u a - u b)| ≤
        secondEffect x y u v a b - firstEffect x y u v a b := by
  rw [← le_sub_iff_add_le', abs_le]
  unfold firstEffect secondEffect
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

end
end NERVA.Dynamics.Interaction
