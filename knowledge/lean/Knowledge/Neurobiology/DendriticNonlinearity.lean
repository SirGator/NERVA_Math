import Mathlib

/-!
# Coincidence detection and nonlinear subunits

Sources / inspiration: MATHLIB, DENDRITES.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.DendriticNonlinearity

def linear (a b : ℝ) : ℝ := a+b
def nonlinear (k a b : ℝ) : ℝ := a+b+k*a*b
theorem single_input_equivalence (k a : ℝ) : nonlinear k a 0 = linear a 0 := by simp [nonlinear,linear]
theorem nonlinear_synergy (k a b : ℝ) : nonlinear k a b-nonlinear k a 0-nonlinear k 0 b = k*a*b := by unfold nonlinear; ring
theorem supralinear (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) : linear a b < nonlinear k a b := by unfold linear nonlinear; have h := mul_pos (mul_pos hk ha) hb; linarith
theorem same_sum_different_output (k : ℝ) (hk : k ≠ 0) : linear 1 1 = linear 2 0 ∧ nonlinear k 1 1 ≠ nonlinear k 2 0 := by constructor; norm_num [linear]; intro h; simp [nonlinear] at h; exact hk (by linarith)
def DendriticBindingTarget (k θ : ℝ) : Prop := nonlinear k 1 0 < θ ∧ nonlinear k 0 1 < θ ∧ θ ≤ nonlinear k 1 1

end Knowledge.Neurobiology.DendriticNonlinearity
