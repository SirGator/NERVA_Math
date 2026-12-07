import Mathlib

/-!
# Squared prediction loss and conditional mean optimality

Sources / inspiration: MATHLIB, PREDINFO.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.ProperScoring

def binaryLoss (p q : ℝ) : ℝ := p*(1-q)^2+(1-p)*q^2
theorem loss_decomposition (p q : ℝ) : binaryLoss p q = p*(1-p)+(q-p)^2 := by unfold binaryLoss; ring
theorem true_probability_minimizes (p q : ℝ) : binaryLoss p p ≤ binaryLoss p q := by rw [loss_decomposition p p, loss_decomposition p q]; nlinarith [sq_nonneg (q-p)]
theorem loss_gap (p q : ℝ) : binaryLoss p q - binaryLoss p p = (q-p)^2 := by rw [loss_decomposition p q,loss_decomposition p p]; ring
theorem equal_loss_iff (p q : ℝ) : binaryLoss p q = binaryLoss p p ↔ q = p := by
  constructor
  · intro h; have h₀ := loss_gap p q; rw [h,sub_self] at h₀; nlinarith
  · intro h; rw [h]
def CalibrationToleranceTarget (p q ε : ℝ) : Prop := binaryLoss p q - binaryLoss p p ≤ ε

end Knowledge.Mathematics.ProperScoring
