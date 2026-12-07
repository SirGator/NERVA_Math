import Mathlib

/-!
# Replay sampling bias in a two-context population

Sources / inspiration: MATHLIB, CLS.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.ArtificialIntelligence.ReplayImportance

noncomputable section

def mix (p a b : ℝ) := p*a+(1-p)*b
theorem sampling_bias (p q a b : ℝ) : mix p a b-mix q a b=(p-q)*(a-b) := by unfold mix; ring
theorem bias_vanishes_equal_effect (p q a : ℝ) : mix p a a=mix q a a := by unfold mix; ring
theorem importance_correction (p q a b : ℝ) (hq : q ≠ 0) (hq1 : 1-q ≠ 0) : q*(p/q*a)+(1-q)*((1-p)/(1-q)*b)=mix p a b := by unfold mix; field_simp [hq,hq1] <;> ring
theorem sampling_bias_bound (p q a b L : ℝ) (h : |a-b| ≤ L) : |mix p a b-mix q a b| ≤ |p-q|*L := by
  rw [sampling_bias,abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end

end Knowledge.ArtificialIntelligence.ReplayImportance
