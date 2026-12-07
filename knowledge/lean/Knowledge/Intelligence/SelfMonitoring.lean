import Mathlib

/-!
# Calibration, internal error estimates and proxy limitations

Sources / inspiration: MATHLIB, CHOLLET, HOT.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Intelligence.SelfMonitoring

def squaredError (prediction actual : ℝ) : ℝ := (prediction-actual)^2
def Underestimates (estimate actual : S → ℝ) : Prop := ∀ s, estimate s≤actual s
def ExactMonitor (monitor : L → ℝ) (observe : S → L) (error : S → ℝ) : Prop := ∀ s, monitor (observe s)=error s
theorem squared_error_nonneg (p a : ℝ) : 0 ≤ squaredError p a := sq_nonneg _
theorem squared_error_zero (p a : ℝ) : squaredError p a = 0 ↔ p = a := by
  unfold squaredError
  constructor
  · intro h
    nlinarith
  · intro h
    simp [h]
theorem monitor_collision (m : L → ℝ) (o : S → L) (e : S → ℝ) (a b : S) (h : o a=o b) (hn : e a≠e b) : ¬ ExactMonitor m o e := by intro hm; exact hn (by rw [← hm a,← hm b,h])
def CalibratedUncertaintyTarget (confidence frequency : S → ℝ) (ε : ℝ) : Prop := ∀ s, |confidence s-frequency s|≤ε

end Knowledge.Intelligence.SelfMonitoring
