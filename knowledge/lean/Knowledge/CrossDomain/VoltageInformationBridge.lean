import Mathlib
import Knowledge.Neurobiology.VoltageGatedPlasticity
import Knowledge.Foundations.Locality

/-!
# Voltage gate is extra information beyond a presynaptic trace

Sources / inspiration: MATHLIB, VOLTAGE-STDP, NERVA-COUPLING.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.VoltageInformationBridge

noncomputable section

open Knowledge.Neurobiology.VoltageGatedPlasticity
open Knowledge.Foundations.Locality
theorem presynaptic_only_insufficient : ¬ FactorsThrough (fun s : ℝ × ℝ => s.1) (fun s => potentiation 1 s.1 s.2 1 0 0) := by
  apply impossible_local_target _ _ (1,0) (1,1) rfl
  norm_num [potentiation,positivePart]
theorem full_pair_sufficient : FactorsThrough (id : ℝ × ℝ → ℝ × ℝ) (fun s => potentiation 1 s.1 s.2 1 0 0) := by exact ⟨fun s => potentiation 1 s.1 s.2 1 0 0,fun _ => rfl⟩

end

end Knowledge.CrossDomain.VoltageInformationBridge
