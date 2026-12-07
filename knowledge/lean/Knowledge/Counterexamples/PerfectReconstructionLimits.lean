import Mathlib
import Knowledge.ArtificialIntelligence.PredictionResidualCoding
import Knowledge.Foundations.Locality

/-!
# Perfect reconstruction with context does not imply isolated residual decoding

Sources / inspiration: MATHLIB, PREDINFO.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Counterexamples.PerfectReconstructionLimits

noncomputable section

open Knowledge.ArtificialIntelligence.PredictionResidualCoding
open Knowledge.Foundations.Locality
theorem residual_cannot_recover_observation : ¬ FactorsThrough (fun s : ℝ × ℝ => residual s.1 s.2) Prod.snd := by
  apply impossible_local_target _ _ (0,0) (1,1)
  · norm_num [residual]
  · norm_num
theorem context_and_residual_suffice : FactorsThrough (fun s : ℝ × ℝ => (s.1,residual s.1 s.2)) Prod.snd := by exact ⟨fun s => reconstruct s.1 s.2,fun s => exact_reconstruction s.1 s.2⟩

end

end Knowledge.Counterexamples.PerfectReconstructionLimits
