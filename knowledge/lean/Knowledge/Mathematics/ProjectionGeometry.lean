import Mathlib

/-!
# Orthogonal residuals and least squares in one dimension

Sources / inspiration: MATHLIB, OJA.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.ProjectionGeometry

noncomputable section

def dot (x y : ℝ × ℝ) : ℝ := x.1*y.1+x.2*y.2
def normSq (x : ℝ × ℝ) : ℝ := dot x x
def residual (x u : ℝ × ℝ) (c : ℝ) : ℝ × ℝ := (x.1-c*u.1,x.2-c*u.2)
theorem residual_expansion (x u : ℝ × ℝ) (c : ℝ) : normSq (residual x u c) = normSq x-2*c*dot x u+c^2*normSq u := by unfold normSq residual dot; ring
theorem unit_projection_orthogonal (x u : ℝ × ℝ) (h : normSq u=1) : dot (residual x u (dot x u)) u = 0 := by unfold normSq dot at h; unfold residual dot; calc
    (x.1-(x.1*u.1+x.2*u.2)*u.1)*u.1+(x.2-(x.1*u.1+x.2*u.2)*u.2)*u.2 = (x.1*u.1+x.2*u.2)*(1-(u.1*u.1+u.2*u.2)) := by ring
    _ = 0 := by rw [h]; ring

theorem unit_least_squares (x u : ℝ × ℝ) (c : ℝ) (h : normSq u=1) : normSq (residual x u (dot x u)) ≤ normSq (residual x u c) := by
  rw [residual_expansion,residual_expansion,h]; nlinarith [sq_nonneg (c-dot x u)]

end

end Knowledge.Mathematics.ProjectionGeometry
