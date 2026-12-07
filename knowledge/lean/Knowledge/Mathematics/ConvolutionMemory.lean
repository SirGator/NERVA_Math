import Mathlib

/-!
# Finite impulse response and superposition

Sources / inspiration: MATHLIB, FADING.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.ConvolutionMemory

noncomputable section

open scoped BigOperators
def filter (k x : Fin n → ℝ) : ℝ := ∑ i, k i * x i
theorem additive (k x y : Fin n → ℝ) : filter k (fun i => x i + y i) = filter k x + filter k y := by simp [filter, mul_add, Finset.sum_add_distrib]
theorem homogeneous (k x : Fin n → ℝ) (c : ℝ) : filter k (fun i => c*x i) = c*filter k x := by
  unfold filter; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
theorem zero_kernel (x : Fin n → ℝ) : filter (fun _ => 0) x = 0 := by simp [filter]
def InvisibleDirection (k x : Fin n → ℝ) : Prop := filter k x = 0
theorem invisible_perturbation (k x y : Fin n → ℝ) (h : InvisibleDirection k y) : filter k (fun i => x i+y i) = filter k x := by rw [additive, h, add_zero]

end

end Knowledge.Mathematics.ConvolutionMemory
