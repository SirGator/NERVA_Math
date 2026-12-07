import Mathlib

/-!
# Divisive normalization with explicit baseline and invariance limits

Sources / inspiration: MATHLIB, NORMALIZATION.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.NormalizationWithBaseline

noncomputable section

def response (σ x y : ℝ) := x/(σ+x+y)
theorem scale_invariant_zero_baseline (k x y : ℝ) (hk : k ≠ 0) : response 0 (k*x) (k*y)=response 0 x y := by
  unfold response; simp only [zero_add]; rw [← mul_add]; by_cases h : x+y=0
  · simp [h]
  · field_simp [hk,h]
theorem baseline_breaks_scaling : response 1 1 1 ≠ response 1 2 2 := by norm_num [response]
theorem competition_derivative_free (σ x y z : ℝ) (hx : 0 ≤ x) (h : 0 < σ+x+y) (hy : y ≤ z) : response σ x z ≤ response σ x y := by
  unfold response; have hz : 0 < σ+x+z := by linarith
  apply (div_le_div_iff₀ hz h).2
  exact mul_le_mul_of_nonneg_left (by linarith) hx

end

end Knowledge.Neurobiology.NormalizationWithBaseline
