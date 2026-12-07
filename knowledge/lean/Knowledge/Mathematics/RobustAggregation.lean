import Mathlib

/-!
# Weighted aggregation and worst case error

Sources / inspiration: MATHLIB, DEGENERACY.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.RobustAggregation

noncomputable section

def combine (α a b : ℝ) : ℝ := α*a+(1-α)*b
theorem constant_preserved (α x : ℝ) : combine α x x=x := by unfold combine; ring
theorem convex_bounds (α a b lo hi : ℝ) (hα : 0≤α) (hα' : α≤1) (ha : lo≤a ∧ a≤hi) (hb : lo≤b ∧ b≤hi) : lo≤combine α a b ∧ combine α a b≤hi := by
  unfold combine; constructor <;> nlinarith [mul_nonneg hα (sub_nonneg.mpr ha.1),mul_nonneg (sub_nonneg.mpr hα') (sub_nonneg.mpr hb.1),mul_nonneg hα (sub_nonneg.mpr ha.2),mul_nonneg (sub_nonneg.mpr hα') (sub_nonneg.mpr hb.2)]
theorem opposing_noise_cancels (x e : ℝ) : combine (1/2) (x+e) (x-e)=x := by unfold combine; ring
theorem common_noise_survives (α x e : ℝ) : combine α (x+e) (x+e)=x+e := constant_preserved α (x+e)

end

end Knowledge.Mathematics.RobustAggregation
