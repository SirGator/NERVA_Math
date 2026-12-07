import Mathlib

/-!
# Scalar shrinkage and sparsity-penalized squared loss

Sources / inspiration: MATHLIB, SPARSE-CODING.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.SoftThreshold

noncomputable section

def loss (x «λ» z : ℝ) : ℝ := (z-x)^2/2+«λ»*|z|
def shrink («λ» x : ℝ) : ℝ := if «λ» < x then x-«λ» else if x < -«λ» then x+«λ» else 0
theorem zero_zone («λ» x : ℝ) (h : |x|≤«λ») : shrink «λ» x=0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h; simp [shrink,not_lt.mpr hu,not_lt.mpr hl]
theorem positive_zone («λ» x : ℝ) (h : «λ»<x) : shrink «λ» x=x-«λ» := by simp [shrink,h]
theorem zero_optimal (x «λ» z : ℝ) (h : |x|≤«λ») : loss x «λ» 0 ≤ loss x «λ» z := by
  have hh : x*z ≤ «λ»*|z| := calc
    x*z ≤ |x*z| := le_abs_self _
    _ = |x| * |z| := abs_mul _ _
    _ ≤ «λ»*|z| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
  simp [loss]; nlinarith [sq_nonneg z]

end

end Knowledge.Mathematics.SoftThreshold
