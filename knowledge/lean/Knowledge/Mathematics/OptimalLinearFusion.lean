import Mathlib

/-!
# Unbiased fusion of independent estimates

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Mathematics.OptimalLinearFusion

def fused (a x y : ℝ) : ℝ := a*x+(1-a)*y
def variance (a v₁ v₂ : ℝ) : ℝ := a^2*v₁+(1-a)^2*v₂
noncomputable def optimalWeight (v₁ v₂ : ℝ) : ℝ := v₂/(v₁+v₂)
theorem equal_estimates (a x : ℝ) : fused a x x = x := by unfold fused; ring
theorem fusion_interval (a x y : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hxy : x ≤ y) : x ≤ fused a x y ∧ fused a x y ≤ y := by unfold fused; constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr hxy),mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hxy)]
theorem equal_variance_reduction (v : ℝ) : variance (1/2) v v = v/2 := by unfold variance; ring
theorem optimality_identity (a v₁ v₂ : ℝ) (h : v₁+v₂ ≠ 0) : (v₁+v₂)*variance a v₁ v₂ - v₁*v₂ = ((v₁+v₂)*a-v₂)^2 := by unfold variance; ring
theorem variance_lower_bound (a v₁ v₂ : ℝ) (h : 0 < v₁+v₂) : v₁*v₂/(v₁+v₂) ≤ variance a v₁ v₂ := by
  apply (div_le_iff₀ h).2; nlinarith [optimality_identity a v₁ v₂ h.ne',sq_nonneg ((v₁+v₂)*a-v₂)]
def CorrelatedFusionTarget (a v₁ v₂ cov : ℝ) : Prop := variance a v₁ v₂ + 2*a*(1-a)*cov ≤ min v₁ v₂

end Knowledge.Mathematics.OptimalLinearFusion
