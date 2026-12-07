import Mathlib

/-!
# Passive intercompartment exchange with distinct leak and coupling modes

Sources / inspiration: MATHLIB, DENDRITES.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Neurobiology.TwoCompartmentExchange

noncomputable section

def firstStep (a k x y : ℝ) := a*x+k*(y-x)
def secondStep (a k x y : ℝ) := a*y+k*(x-y)
theorem common_mode (a k x y : ℝ) : firstStep a k x y+secondStep a k x y=a*(x+y) := by unfold firstStep secondStep; ring
theorem differential_mode (a k x y : ℝ) : firstStep a k x y-secondStep a k x y=(a-2*k)*(x-y) := by unfold firstStep secondStep; ring
theorem symmetric_input_stays_symmetric (a k x : ℝ) : firstStep a k x x=secondStep a k x x := by simp [firstStep,secondStep]
theorem differential_erasure (a k x y : ℝ) (h : a=2*k) : firstStep a k x y=secondStep a k x y := by
  have he := differential_mode a k x y; rw [h] at he; linarith

end

end Knowledge.Neurobiology.TwoCompartmentExchange
