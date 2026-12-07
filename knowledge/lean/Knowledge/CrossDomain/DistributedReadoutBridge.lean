import Mathlib
import Knowledge.Neurobiology.PopulationCode
import Knowledge.Foundations.Locality

/-!
# Population readout cancels common noise but scalar total loses the stimulus

Sources / inspiration: MATHLIB, MIXED-SELECTIVITY, NERVA-FRAME.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.DistributedReadoutBridge

noncomputable section

open Knowledge.Neurobiology.PopulationCode
open Knowledge.Foundations.Locality
theorem total_cannot_recover_stimulus (g b : ℝ) : ¬ FactorsThrough (fun s => total (encode s g b)) (id : ℝ → ℝ) := by
  apply impossible_local_target _ _ 0 1
  · simp [total_signal_free]
  · norm_num
theorem difference_can_recover (g b : ℝ) (hg : g≠0) : FactorsThrough (fun s => difference (encode s g b)) (id : ℝ → ℝ) := by
  refine ⟨fun z => z/(2*g),?_⟩; intro s; rw [differential_signal]; simp only [id_eq]; field_simp

end

end Knowledge.CrossDomain.DistributedReadoutBridge
