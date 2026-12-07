import Mathlib

/-!
# Scalar intrinsic excitability adaptation and moment mismatch

Sources / inspiration: MATHLIB, SPIKING-ICA.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Neurobiology.IntrinsicCodingGain

noncomputable section

def output (g b x : ℝ) := g*x+b
def biasStep (η target b y : ℝ) := b+η*(target-y)
theorem bias_response_error (η t g b x : ℝ) : t-output g (biasStep η t b (output g b x)) x=(1-η)*(t-output g b x) := by unfold output biasStep; ring
theorem same_bias_difference (g b x y : ℝ) : output g b x-output g b y=g*(x-y) := by unfold output; ring
theorem zero_gain_collision (b x y : ℝ) : output 0 b x=output 0 b y := by simp [output]

end

end Knowledge.Neurobiology.IntrinsicCodingGain
