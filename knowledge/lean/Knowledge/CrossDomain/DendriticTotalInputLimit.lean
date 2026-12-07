import Mathlib
import Knowledge.Neurobiology.DendriticSaturationBranches
import Knowledge.Foundations.Locality

/-!
# Branch saturation makes total input insufficient for somatic response

Sources / inspiration: MATHLIB, DENDRITES, NERVA-COUPLING.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.CrossDomain.DendriticTotalInputLimit

noncomputable section

open Knowledge.Neurobiology.DendriticSaturationBranches
open Knowledge.Foundations.Locality
theorem total_input_insufficient : ¬FactorsThrough (fun p : ℝ × ℝ => p.1+p.2) (fun p => soma 1 p.1 p.2) := by
  apply impossible_local_target _ _ (2,0) (1,1)
  · norm_num
  · exact two_branch_sum_not_total_saturation
theorem branch_outputs_sufficient (cap : ℝ) : FactorsThrough (fun p : ℝ × ℝ => (branch cap p.1,branch cap p.2)) (fun p => soma cap p.1 p.2) := by exact ⟨fun p => p.1+p.2,fun _ => rfl⟩

end

end Knowledge.CrossDomain.DendriticTotalInputLimit
