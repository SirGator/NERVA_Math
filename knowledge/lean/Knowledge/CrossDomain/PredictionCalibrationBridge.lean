import Mathlib
import Knowledge.Mathematics.ProperScoring

/-!
# Prediction loss separates irreducible uncertainty from model error

Sources / inspiration: MATHLIB, PREDINFO, NERVA-FRAME.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.PredictionCalibrationBridge

open Knowledge.Mathematics.ProperScoring
def IrreducibleLoss (p : ℝ) : ℝ := p*(1-p)
theorem irreducible_lower_bound (p q : ℝ) : IrreducibleLoss p≤binaryLoss p q := by unfold IrreducibleLoss; rw [loss_decomposition]; nlinarith [sq_nonneg (q-p)]
theorem uncertainty_half (q : ℝ) : (1:ℝ)/4≤binaryLoss (1/2) q := by have h := irreducible_lower_bound (1/2) q; norm_num [IrreducibleLoss] at h; exact h
theorem improvement_iff_closer (p a b : ℝ) : binaryLoss p a<binaryLoss p b ↔ (a-p)^2<(b-p)^2 := by rw [loss_decomposition p a,loss_decomposition p b]; constructor <;> intro h <;> linarith
def InternallyCalibratedTarget (p q : S → ℝ) (ε : ℝ) : Prop := ∀ s, binaryLoss (p s) (q s)-IrreducibleLoss (p s)≤ε

end Knowledge.CrossDomain.PredictionCalibrationBridge
