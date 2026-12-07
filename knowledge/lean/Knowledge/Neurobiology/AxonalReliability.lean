import Mathlib
import Knowledge.Mathematics.FiniteChannelErrors

/-!
# Independent binary transmission errors along axonal stages

Sources / inspiration: MATHLIB, SHANNON, CONNECTOME.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.AxonalReliability

open Knowledge.Mathematics.FiniteChannelErrors
def pathError (p q r : ℝ) : ℝ := composeError (composeError p q) r
theorem path_reliability (p q r : ℝ) : reliability (pathError p q r)=reliability p*reliability q*reliability r := by unfold pathError; rw [reliability_multiplies,reliability_multiplies]
theorem fair_middle_erases (p r : ℝ) : pathError p (1/2) r=1/2 := by unfold pathError; rw [fair_noise_erases,compose_comm,fair_noise_erases]
theorem no_noise_chain : pathError 0 0 0=0 := by norm_num [pathError,composeError]
def IndependentNoisePathTarget (p q r ε : ℝ) : Prop := pathError p q r≤ε

end Knowledge.Neurobiology.AxonalReliability
