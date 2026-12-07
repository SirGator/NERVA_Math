import Mathlib
import Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair
import Knowledge.Foundations.Locality

/-!
# A balanced temporal filter cannot be reduced to the current input

Sources / inspiration: MATHLIB, FADING, NERVA-COUPLING.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.CrossDomain.TemporalFilterLocality

noncomputable section

open Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair
open Knowledge.Foundations.Locality
theorem current_input_insufficient : ¬FactorsThrough (fun p : ℝ × ℝ => p.1) (fun p => response 1 1 p.1 p.2) := by
  apply impossible_local_target _ _ (1,0) (1,1)
  · rfl
  · norm_num [response]
theorem temporal_difference_sufficient (a : ℝ) : FactorsThrough (fun p : ℝ × ℝ => p.1-p.2) (fun p => response a a p.1 p.2) := by
  refine ⟨fun d => a*d,?_⟩; intro p; exact (balanced_detects_change a p.1 p.2).symm

end

end Knowledge.CrossDomain.TemporalFilterLocality
