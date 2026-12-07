import Mathlib
import Knowledge.Neurobiology.AdaptiveCentering
import Knowledge.Foundations.Locality

/-!
# Centered neural signals cannot recover absolute levels without context

Sources / inspiration: MATHLIB, ADAPTIVE-CODE, NERVA-COUPLING.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.CrossDomain.AdaptiveCodeAmbiguity

noncomputable section

open Knowledge.Neurobiology.AdaptiveCentering
open Knowledge.Foundations.Locality
theorem centered_absolute_impossible : ¬FactorsThrough (fun p : ℝ × ℝ => centered p.1 p.2) (fun p => p.2) := by
  apply impossible_local_target _ _ (0,1) (2,3)
  · norm_num [centered]
  · norm_num
theorem baseline_restores_absolute : FactorsThrough (fun p : ℝ × ℝ => (p.1,centered p.1 p.2)) (fun p => p.2) := by
  refine ⟨fun p => p.1+p.2,?_⟩; intro p; change p.1+centered p.1 p.2=p.2; unfold centered; ring

end

end Knowledge.CrossDomain.AdaptiveCodeAmbiguity
