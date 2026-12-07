import Mathlib

/-!
# Finite kernel mixtures and convex expectation bounds

Sources / inspiration: MATHLIB.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Mathematics.FiniteKernelMixtures

noncomputable section

open scoped BigOperators
def mix (p : ℝ) (f g : I → ℝ) (i : I) := p*f i+(1-p)*g i
theorem mix_mass [Fintype I] (p : ℝ) (f g : I → ℝ) (hf : ∑ i,f i=1) (hg : ∑ i,g i=1) : ∑ i,mix p f g i=1 := by
  simp only [mix,Finset.sum_add_distrib,← Finset.mul_sum,hf,hg,mul_one]; ring
theorem mix_nonnegative (p : ℝ) (f g : I → ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (hf : ∀ i,0 ≤ f i) (hg : ∀ i,0 ≤ g i) (i : I) : 0 ≤ mix p f g i := by
  exact add_nonneg (mul_nonneg hp (hf i)) (mul_nonneg (by linarith) (hg i))
theorem mix_agreement (p : ℝ) (f g : I → ℝ) (i : I) (h : f i=g i) : mix p f g i=f i := by unfold mix; rw [← h]; ring

end

end Knowledge.Mathematics.FiniteKernelMixtures
