import Mathlib

/-!
# Mean-field closure fails in presence of heterogeneity

Sources / inspiration: MATHLIB, AVALANCHES.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Emergence.NonlinearMeanFieldClosure

noncomputable section

def mean (a b : ℝ) := (a+b)/2
def meanSquared (a b : ℝ) := (a^2+b^2)/2
theorem closure_residual (a b : ℝ) : meanSquared a b-(mean a b)^2=(a-b)^2/4 := by unfold meanSquared mean; ring
theorem nonlinear_mean_gap (a b : ℝ) : (mean a b)^2≤meanSquared a b := by have h := closure_residual a b; nlinarith [sq_nonneg (a-b)]
theorem identical_mean_different_next : mean 0 2=mean 1 1 ∧ meanSquared 0 2≠meanSquared 1 1 := by norm_num [mean,meanSquared]

end

end Knowledge.Emergence.NonlinearMeanFieldClosure
