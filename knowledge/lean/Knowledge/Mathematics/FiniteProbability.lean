import Mathlib

/-!
# Finite distributions, expectations and observational constraints

Sources / inspiration: SHANNON, MATHLIB.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.FiniteProbability

open scoped BigOperators

def Normalized [Fintype I] (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i,p i = 1
def expectation [Fintype I] (p x : I → ℝ) : ℝ := ∑ i,p i*x i
def variance [Fintype I] (p x : I → ℝ) : ℝ := expectation p (fun i => (x i-expectation p x)^2)
def SameMoments [Fintype I] (p q : I → ℝ) (features : Set (I → ℝ)) : Prop := ∀ f ∈ features, expectation p f = expectation q f

theorem expectation_constant [Fintype I] (p : I → ℝ) (hp : Normalized p) (c : ℝ) : expectation p (fun _ => c) = c := by unfold expectation; rw [← Finset.sum_mul,hp.2,one_mul]
theorem expectation_add [Fintype I] (p x y : I → ℝ) : expectation p (fun i => x i+y i) = expectation p x+expectation p y := by simp [expectation,mul_add,Finset.sum_add_distrib]
theorem expectation_mono [Fintype I] (p x y : I → ℝ) (hp : Normalized p) (h : ∀ i, x i ≤ y i) : expectation p x ≤ expectation p y := by exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i))
theorem variance_nonnegative [Fintype I] (p x : I → ℝ) (hp : Normalized p) : 0 ≤ variance p x := by unfold variance expectation; exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _))
theorem expectation_bounded [Fintype I] (p x : I → ℝ) (hp : Normalized p) (a b : ℝ) (ha : ∀ i,a ≤ x i) (hb : ∀ i,x i ≤ b) : a ≤ expectation p x ∧ expectation p x ≤ b := by
  constructor
  · rw [← expectation_constant p hp a]; exact expectation_mono p _ _ hp ha
  · rw [← expectation_constant p hp b]; exact expectation_mono p _ _ hp hb

end Knowledge.Mathematics.FiniteProbability
