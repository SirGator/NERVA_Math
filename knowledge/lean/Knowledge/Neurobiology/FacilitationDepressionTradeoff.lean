import Mathlib

/-!
# Two-pulse facilitation competing with resource depletion

Sources / inspiration: MATHLIB, RELEASE-CODE, SHORTTERM.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Neurobiology.FacilitationDepressionTradeoff

noncomputable section

def response1 (u : ℝ) := u
def response2 (u f : ℝ) := (u+f*(1-u))*(1-u)
theorem paired_difference (u f : ℝ) : response2 u f-response1 u=f*(1-u)^2-u^2 := by unfold response1 response2; ring
theorem facilitation_dominates (u f : ℝ) (h : u^2 < f*(1-u)^2) : response1 u < response2 u f := by linarith [paired_difference u f]
theorem depression_dominates (u f : ℝ) (h : f*(1-u)^2 < u^2) : response2 u f < response1 u := by linarith [paired_difference u f]
theorem no_facilitation (u : ℝ) (h : u≠0) : response2 u 0 < response1 u := by
  apply depression_dominates; simp [sq_pos_of_ne_zero h]

end

end Knowledge.Neurobiology.FacilitationDepressionTradeoff
