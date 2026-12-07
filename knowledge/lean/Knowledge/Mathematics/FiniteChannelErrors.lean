import Mathlib

/-!
# Binary channel composition and reliability decay

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.FiniteChannelErrors

def composeError (p q : ℝ) : ℝ := p*(1-q)+(1-p)*q
def reliability (p : ℝ) : ℝ := 1-2*p
theorem reliability_multiplies (p q : ℝ) : reliability (composeError p q) = reliability p * reliability q := by unfold reliability composeError; ring
theorem noiseless_identity (p : ℝ) : composeError p 0 = p := by simp [composeError]
theorem fair_noise_erases (p : ℝ) : composeError p (1/2) = 1/2 := by unfold composeError; ring
theorem compose_comm (p q : ℝ) : composeError p q = composeError q p := by unfold composeError; ring
theorem compose_assoc (p q r : ℝ) : composeError (composeError p q) r = composeError p (composeError q r) := by unfold composeError; ring
def ReliableTransmissionTarget (p ε : ℝ) : Prop := 0 ≤ p ∧ p ≤ ε ∧ ε < 1/2

end Knowledge.Mathematics.FiniteChannelErrors
