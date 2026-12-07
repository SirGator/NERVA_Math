import Mathlib

/-!
# Coincidence statistics versus independent firing marginals

Sources / inspiration: MATHLIB, STDP, TRIPLET.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.PairedSpikeCovariance

noncomputable section

def covariance (p q joint : ℝ) := joint-p*q
theorem independent_zero (p q : ℝ) : covariance p q (p*q)=0 := by simp [covariance]
theorem same_marginals_different_coincidence : covariance (1/2) (1/2) 0 ≠ covariance (1/2) (1/2) (1/2) := by norm_num [covariance]
theorem positive_correlation_excess (p q j : ℝ) : 0 < covariance p q j ↔ p*q < j := by unfold covariance; exact sub_pos
theorem covariance_under_complement (p q j : ℝ) : covariance p (1-q) (p-j) = -covariance p q j := by unfold covariance; ring

end

end Knowledge.Neurobiology.PairedSpikeCovariance
