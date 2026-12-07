import Mathlib

/-!
# Mean and variance under two-component mixture

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Mathematics.MixtureVariance

noncomputable section

def mixtureMean (p a b : ℝ) := p*a+(1-p)*b
def mixtureVariance (p a b va vb : ℝ) := p*va+(1-p)*vb+p*(1-p)*(a-b)^2
theorem variance_decomposition (p a b va vb : ℝ) :
  p*(va+(a-mixtureMean p a b)^2)+(1-p)*(vb+(b-mixtureMean p a b)^2)=mixtureVariance p a b va vb := by unfold mixtureMean mixtureVariance; ring
theorem heterogeneity_cost (p a b va vb : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : p*va+(1-p)*vb ≤ mixtureVariance p a b va vb := by
  unfold mixtureVariance; have h := mul_nonneg (mul_nonneg h0 (show 0 ≤ 1-p by linarith)) (sq_nonneg (a-b)); linarith
theorem same_mean_no_extra (p a va vb : ℝ) : mixtureVariance p a a va vb=p*va+(1-p)*vb := by unfold mixtureVariance; ring

end

end Knowledge.Mathematics.MixtureVariance
