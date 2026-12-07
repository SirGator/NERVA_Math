import Mathlib

/-!
# Synaptic gain adaptation around a target response

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.AdaptiveTransmission

noncomputable section

def gainStep (η target gain input : ℝ) := gain+η*(target-gain*input)*input
def error (target gain input : ℝ) := target-gain*input
theorem error_step (η t g x : ℝ) : error t (gainStep η t g x) x=(1-η*x^2)*error t g x := by unfold error gainStep; ring
theorem no_stimulus_no_change (η t g : ℝ) : gainStep η t g 0=g := by simp [gainStep]
theorem exact_one_step (η t g x : ℝ) (h : η*x^2=1) : error t (gainStep η t g x) x=0 := by rw [error_step,h]; ring

end

end Knowledge.Neurobiology.AdaptiveTransmission
