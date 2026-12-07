import Mathlib
import Knowledge.Neurobiology.LocalCalciumIntegration
import Knowledge.Foundations.Locality

/-!
# Pulse count loses calcium-dependent learning information

Sources / inspiration: MATHLIB, NERVA-COUPLING, VOLTAGE-STDP.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.CrossDomain.TemporalCalciumLocality

noncomputable section

open Knowledge.Neurobiology.LocalCalciumIntegration
open Knowledge.Foundations.Locality
theorem summed_pulses_insufficient : ¬FactorsThrough (fun p : ℝ × ℝ => p.1+p.2) (fun p => twoPulses (1/2) 0 p.1 p.2) := by
  apply impossible_local_target _ _ (1,0) (0,1)
  · norm_num
  · norm_num [twoPulses,calciumStep]
theorem ordered_pair_sufficient : FactorsThrough (id : ℝ × ℝ → ℝ × ℝ) (fun p => twoPulses (1/2) 0 p.1 p.2) := ⟨fun p => twoPulses (1/2) 0 p.1 p.2,fun _ => rfl⟩

end

end Knowledge.CrossDomain.TemporalCalciumLocality
