import Mathlib

/-!
# Feedback adaptation of baseline excitability

Sources / inspiration: MATHLIB, ZENKE, COMPENSATION.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.IntrinsicHomeostaticAdaptation

noncomputable section

def activity (input bias : ℝ) : ℝ := input+bias
def step (η target input bias : ℝ) : ℝ := bias+η*(target-activity input bias)
theorem target_fixed (η target input : ℝ) : step η target input (target-input)=target-input := by unfold step activity; ring
theorem error_step (η target input bias : ℝ) : target-activity input (step η target input bias)=(1-η)*(target-activity input bias) := by unfold step activity; ring
theorem exact_correction (target input bias : ℝ) : activity input (step 1 target input bias)=target := by unfold step activity; ring
theorem changed_input_residual (target oldInput newInput : ℝ) : activity newInput (target-oldInput)-target=newInput-oldInput := by unfold activity; ring

end

end Knowledge.Neurobiology.IntrinsicHomeostaticAdaptation
