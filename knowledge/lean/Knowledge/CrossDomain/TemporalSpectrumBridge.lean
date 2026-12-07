import Mathlib
import Knowledge.Mathematics.FiniteFourierToy
import Knowledge.Foundations.Locality

/-!
# Rate summary loses alternating component of a two-bin signal

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.TemporalSpectrumBridge

noncomputable section

open Knowledge.Mathematics.FiniteFourierToy
open Knowledge.Foundations.Locality
theorem dc_insufficient_for_full_trace : ¬ FactorsThrough (fun x : ℝ × ℝ => (encode x).1) id := by
  apply impossible_local_target _ _ (1,0) (0,1)
  · norm_num [encode]
  · norm_num
theorem full_transform_sufficient : FactorsThrough encode id := by exact ⟨decode,inverse⟩

end

end Knowledge.CrossDomain.TemporalSpectrumBridge
