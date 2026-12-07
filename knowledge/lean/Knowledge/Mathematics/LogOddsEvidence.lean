import Mathlib

/-!
# Additive evidence in odds coordinates

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Mathematics.LogOddsEvidence

noncomputable section

def oddsUpdate (o likelihoodRatio : ℝ) := o*likelihoodRatio
def oddsToProbability (o : ℝ) := o/(1+o)
theorem independent_evidence_order (o a b : ℝ) : oddsUpdate (oddsUpdate o a) b = oddsUpdate (oddsUpdate o b) a := by unfold oddsUpdate; ring
theorem inverse_evidence (o a : ℝ) (ha : a ≠ 0) : oddsUpdate (oddsUpdate o a) a⁻¹ = o := by unfold oddsUpdate; field_simp [ha]
theorem log_evidence (o r : ℝ) (ho : 0 < o) (hr : 0 < r) : Real.log (oddsUpdate o r) = Real.log o+Real.log r := by
  unfold oddsUpdate; exact Real.log_mul ho.ne' hr.ne'
theorem probability_bounded (o : ℝ) (ho : 0 ≤ o) : 0 ≤ oddsToProbability o ∧ oddsToProbability o < 1 := by
  unfold oddsToProbability; constructor
  · positivity
  · apply (div_lt_iff₀ (by linarith : 0 < 1+o)).2; linarith

end

end Knowledge.Mathematics.LogOddsEvidence
