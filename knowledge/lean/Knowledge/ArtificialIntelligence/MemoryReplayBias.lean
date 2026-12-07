import Mathlib

/-!
# Replay weighting and distribution shift

Sources / inspiration: MATHLIB, CLS, SLEEP-HOMEOSTASIS.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.ArtificialIntelligence.MemoryReplayBias

def mixture (α old new : ℝ) : ℝ := α*old+(1-α)*new
theorem mixture_old (old new : ℝ) : mixture 1 old new = old := by unfold mixture; ring
theorem mixture_new (old new : ℝ) : mixture 0 old new = new := by unfold mixture; ring
theorem mixture_shift (a b old new : ℝ) : mixture a old new - mixture b old new = (a-b)*(old-new) := by unfold mixture; ring
theorem mixture_between (α old new : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1) (h : old ≤ new) : old ≤ mixture α old new ∧ mixture α old new ≤ new := by
  unfold mixture; constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
def ReplayCoverageTarget (seen : Set X) (replay : List X) : Prop := ∀ x ∈ seen, x ∈ replay

end Knowledge.ArtificialIntelligence.MemoryReplayBias
