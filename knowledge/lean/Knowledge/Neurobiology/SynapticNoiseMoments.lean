import Mathlib

/-!
# Bernoulli synaptic transmission moments for a single weighted event

Sources / inspiration: MATHLIB, RELEASE-CODE.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Neurobiology.SynapticNoiseMoments

noncomputable section

def expectedRelease (p w : ℝ) := p*w
def secondMoment (p w : ℝ) := p*w^2
def variance (p w : ℝ) := secondMoment p w-(expectedRelease p w)^2
theorem variance_formula (p w : ℝ) : variance p w=p*(1-p)*w^2 := by unfold variance secondMoment expectedRelease; ring
theorem variance_nonnegative (p w : ℝ) (hp : 0≤p) (hp1 : p≤1) : 0≤variance p w := by
  rw [variance_formula]; exact mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1)) (sq_nonneg _)
theorem variance_maximum (p w : ℝ) : variance p w≤w^2/4 := by
  rw [variance_formula]
  nlinarith [mul_nonneg (sq_nonneg (p-1/2)) (sq_nonneg w)]
theorem deterministic_release_zero_variance (w : ℝ) : variance 1 w=0 := by simp [variance_formula]

end

end Knowledge.Neurobiology.SynapticNoiseMoments
