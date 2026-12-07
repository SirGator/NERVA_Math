import Mathlib

/-!
# Probabilistic vesicle release and expected transmission toy model

Sources / inspiration: MATHLIB, STDP.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Neurobiology.SynapticRelease

def expectedRelease (p amplitude : ℝ) : ℝ := p*amplitude
def releaseVariance (p amplitude : ℝ) : ℝ := p*(1-p)*amplitude^2
theorem release_variance_nonneg (p a : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) : 0 ≤ releaseVariance p a := by unfold releaseVariance; exact mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sq_nonneg a)
theorem no_release (a : ℝ) : expectedRelease 0 a = 0 := by simp [expectedRelease]
theorem certain_release (a : ℝ) : expectedRelease 1 a = a ∧ releaseVariance 1 a = 0 := by simp [expectedRelease,releaseVariance]
theorem mean_not_identify_release : expectedRelease (1/2) 2 = expectedRelease 1 1 ∧ releaseVariance (1/2) 2 ≠ releaseVariance 1 1 := by norm_num [expectedRelease,releaseVariance]
def ReleasePlasticityTarget (p : S → ℝ) (step : S → S) : Prop := ∀ s, 0 ≤ p (step s) ∧ p (step s) ≤ 1

end Knowledge.Neurobiology.SynapticRelease
