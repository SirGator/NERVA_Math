import Mathlib

/-!
# Biased random-walk single-step moments

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Mathematics.CoupledRandomWalk

noncomputable section

def drift (p : ℝ) := 2*p-1
def stepVariance (p : ℝ) := 4*p*(1-p)
theorem second_moment (p : ℝ) : p*1^2+(1-p)*(-1)^2=1 := by ring
theorem variance_identity (p : ℝ) : stepVariance p=1-(drift p)^2 := by unfold stepVariance drift; ring
theorem variance_bound (p : ℝ) : stepVariance p ≤ 1 := by rw [variance_identity]; nlinarith [sq_nonneg (drift p)]
theorem fair_walk_zero_drift : drift (1/2)=0 := by norm_num [drift]
theorem deterministic_zero_variance : stepVariance 0=0 ∧ stepVariance 1=0 := by norm_num [stepVariance]

end

end Knowledge.Mathematics.CoupledRandomWalk
