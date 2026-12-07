import Mathlib

/-!
# Energy differences for one-coordinate binary updates

Sources / inspiration: MATHLIB, HOPFIELD.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Mathematics.QuadraticPotential

noncomputable section

def energy (w h x y : ℝ) := -w*x*y-h*x
theorem flip_difference (w h x y : ℝ) : energy w h (-x) y-energy w h x y=2*x*(w*y+h) := by unfold energy; ring
theorem aligned_no_improvement (w h x y : ℝ) (ha : 0 ≤ x*(w*y+h)) : energy w h x y ≤ energy w h (-x) y := by rw [← sub_nonneg]; rw [flip_difference]; linarith
theorem anti_aligned_flip (w h x y : ℝ) (ha : x*(w*y+h)<0) : energy w h (-x) y < energy w h x y := by rw [← sub_neg]; rw [flip_difference]; linarith

end

end Knowledge.Mathematics.QuadraticPotential
