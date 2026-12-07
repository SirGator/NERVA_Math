import Mathlib
import Knowledge.Neurobiology.ReleaseRecoveryIdentifiability
import Knowledge.Foundations.Locality

/-!
# A second response resolves one ambiguity in synaptic release

Sources / inspiration: MATHLIB, RELEASE-CODE, NERVA-COUPLING.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.CrossDomain.PairedPulseObservationBridge

noncomputable section

open Knowledge.Neurobiology.ReleaseRecoveryIdentifiability
open Knowledge.Foundations.Locality
theorem first_pulse_not_enough : ¬FactorsThrough (fun p : ℝ × ℝ => p.1) (fun p => secondResponse p.1 p.2) := by
  apply impossible_local_target _ _ (1/2,0) (1/2,1) rfl
  norm_num [paired_pulse_formula]
theorem two_measurements_identify (u r s : ℝ) (hu : u≠0) (h : (u,secondResponse u r)=(u,secondResponse u s)) : r=s := by
  exact paired_pulse_identifies_recovery u r s hu (congrArg Prod.snd h)

end

end Knowledge.CrossDomain.PairedPulseObservationBridge
