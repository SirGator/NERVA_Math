import Mathlib

/-!
# Repeated depletion and recovery, discrete fixed point

Sources / inspiration: MATHLIB, SHORTTERM, RELEASE-CODE.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.SynapticResourceEquilibrium

noncomputable section

def step (u r x : ℝ) := r+(1-r)*(1-u)*x
def fixedResource (u r : ℝ) := r/(1-(1-r)*(1-u))
theorem fixed_point (u r : ℝ) (h : 1-(1-r)*(1-u)≠0) : step u r (fixedResource u r)=fixedResource u r := by unfold step fixedResource; field_simp [h]; ring
theorem difference_contract (u r x y : ℝ) : step u r x-step u r y=(1-r)*(1-u)*(x-y) := by unfold step; ring
theorem full_recovery (u x : ℝ) : step u 1 x=1 := by simp [step]
theorem resource_interval (u r x : ℝ) (hu : 0≤u) (hu' : u≤1) (hr : 0≤r) (hr' : r≤1) (hx : 0≤x) (hx' : x≤1) : 0 ≤ step u r x ∧ step u r x≤1 := by
  have hA : 0≤(1-r)*(1-u) := mul_nonneg (by linarith) (by linarith)
  have hB : (1-r)*(1-u)≤1-r := by nlinarith [mul_nonneg (show 0≤1-r by linarith) hu]
  unfold step; constructor
  · exact add_nonneg hr (mul_nonneg hA hx)
  · have hC := mul_le_mul_of_nonneg_left hx' hA; nlinarith

end

end Knowledge.Neurobiology.SynapticResourceEquilibrium
