import Mathlib

/-!
# Divisive normalization toy model

Sources / inspiration: MATHLIB, ZENKE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.DivisiveGain

noncomputable def normalized (x σ pool : ℝ) : ℝ := x/(σ+pool)
theorem normalized_nonneg (x σ p : ℝ) (hx : 0 ≤ x) (h : 0 < σ+p) : 0 ≤ normalized x σ p := div_nonneg hx h.le
theorem normalized_le_one (x σ p : ℝ) (h : 0 < σ+p) (hx : x ≤ σ+p) : normalized x σ p ≤ 1 := by unfold normalized; exact (div_le_iff₀ h).2 (by simpa using hx)
theorem gain_decreases_with_pool (x σ p q : ℝ) (hx : 0 ≤ x) (hp : 0 < σ+p) (hpq : p ≤ q) : normalized x σ q ≤ normalized x σ p := by
  have hq : 0 < σ+q := by linarith
  unfold normalized; apply (div_le_div_iff₀ hq hp).2; nlinarith [mul_nonneg hx (sub_nonneg.mpr hpq)]
theorem same_pool_order (x y σ p : ℝ) (h : 0 < σ+p) (hxy : x < y) : normalized x σ p < normalized y σ p := (div_lt_div_right h).2 hxy
theorem zero_input (σ p : ℝ) : normalized 0 σ p = 0 := by simp [normalized]
def SelectivityUnderNormalizationTarget (x y σ p δ : ℝ) : Prop := δ ≤ normalized x σ p-normalized y σ p

end Knowledge.Neurobiology.DivisiveGain
