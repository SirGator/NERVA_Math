module

public import Mathlib.Data.Real.Basic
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

end
end NERVA.Dynamics.Interaction
