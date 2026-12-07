import Mathlib
import Knowledge.Neurobiology.SynapticWorkingMemory
import Knowledge.Foundations.Locality

/-!
# A silent synaptic state may become discriminable under an intervention

Sources / inspiration: MATHLIB, SYNAPTIC-WM, NERVA-DEFERRED.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.LatentMemoryCueBridge

noncomputable section

open Knowledge.Neurobiology.SynapticWorkingMemory
open Knowledge.Foundations.Locality
theorem silent_observation_insufficient : ¬ FactorsThrough (fun u : ℝ => recall u 0) (id : ℝ → ℝ) := by
  apply impossible_local_target _ _ 0 1
  · simp [no_cue_silent]
  · norm_num
theorem revealing_cue_sufficient (x : ℝ) (hx : x≠0) : FactorsThrough (fun u => recall u x) (id : ℝ → ℝ) := by
  refine ⟨fun y => y/x,?_⟩; intro u; simp [recall,hx]
def NativeCueAccessTarget (native : ℝ → ℝ → ℝ) (u v : ℝ) : Prop := native u 0=native v 0 ∧ ∃ x, native u x≠native v x

end

end Knowledge.CrossDomain.LatentMemoryCueBridge
