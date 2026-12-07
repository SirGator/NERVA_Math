import Mathlib

/-!
# Directional learning interference and positive semidefinite two-feature geometry

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Mathematics.QuadraticFormLearning

noncomputable section

def quad (a b c x y : ℝ) := a*x^2+2*b*x*y+c*y^2
theorem complete_square (a b c x y : ℝ) (ha : a ≠ 0) : a*quad a b c x y = (a*x+b*y)^2+(a*c-b^2)*y^2 := by unfold quad; ring
theorem nonnegative_quadratic (a b c x y : ℝ) (ha : 0 < a) (hd : b^2 ≤ a*c) : 0 ≤ quad a b c x y := by
  have h := complete_square a b c x y ha.ne'
  have hprod : 0 ≤ (a*c-b^2)*y^2 := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg y)
  have hp : 0 ≤ a*quad a b c x y := by rw [h]; positivity
  exact nonneg_of_mul_nonneg_right hp ha
theorem negative_direction (a b c : ℝ) (ha : 0 < a) (hd : a*c < b^2) : quad a b c (-b) a < 0 := by
  have he : quad a b c (-b) a = a*(a*c-b^2) := by unfold quad; ring
  rw [he]; exact mul_neg_of_pos_of_neg ha (sub_neg.mpr hd)

end

end Knowledge.Mathematics.QuadraticFormLearning
