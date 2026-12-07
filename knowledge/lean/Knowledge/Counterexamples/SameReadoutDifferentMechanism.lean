import Mathlib
import Knowledge.Neurobiology.CompensatingConductances
import Knowledge.Neurobiology.ResourceRecovery

/-!
# Functional agreement can hide distinct mechanisms

Sources / inspiration: MATHLIB, COMPENSATION, NERVA-COUPLING.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Counterexamples.SameReadoutDifferentMechanism

open Knowledge.Neurobiology.CompensatingConductances
theorem distinct_parameters_same_baseline : (1:ℝ)≠2 ∧ drive 1 2 1 1=drive 2 1 1 1 := by norm_num [drive]
theorem changed_context_disagrees : drive 1 2 1 0≠drive 2 1 1 0 := by norm_num [drive]
theorem equal_rate_not_equal_resource : Knowledge.Neurobiology.ResourceRecovery.release 1 (1/2)=Knowledge.Neurobiology.ResourceRecovery.release (1/2) 1 ∧ (1/2:ℝ)≠1 := by norm_num [Knowledge.Neurobiology.ResourceRecovery.release]

end Knowledge.Counterexamples.SameReadoutDifferentMechanism
