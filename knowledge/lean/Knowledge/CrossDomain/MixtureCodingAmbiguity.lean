import Mathlib
import Knowledge.Mathematics.MixtureVariance
import Knowledge.Emergence.NonlinearMeanFieldClosure

/-!
# Population means can hide heterogeneous network responses

Sources / inspiration: MATHLIB, ADAPTIVE-CODE, NERVA-FRAME.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.CrossDomain.MixtureCodingAmbiguity

noncomputable section

open Knowledge.Mathematics.MixtureVariance
open Knowledge.Emergence.NonlinearMeanFieldClosure
theorem equal_mix_mean_square (a b : ℝ) : mixtureMean (1/2) a b=mean a b := by unfold mixtureMean mean; ring
theorem hidden_variance : mixtureMean (1/2) 0 2=mixtureMean (1/2) 1 1 ∧ mixtureVariance (1/2) 0 2 0 0 ≠ mixtureVariance (1/2) 1 1 0 0 := by norm_num [mixtureMean,mixtureVariance]
theorem mean_closure_requires_homogeneity (a b : ℝ) (h : meanSquared a b=(mean a b)^2) : a=b := by
  have hc := closure_residual a b; rw [h,sub_self] at hc
  nlinarith [sq_nonneg (a-b)]

end

end Knowledge.CrossDomain.MixtureCodingAmbiguity
