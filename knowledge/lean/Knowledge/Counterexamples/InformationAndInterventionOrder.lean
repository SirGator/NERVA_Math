import Mathlib
import Knowledge.Foundations.InterventionCommutation

/-!
# Observational commutation does not imply actual commutation

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Counterexamples.InformationAndInterventionOrder

noncomputable section

open Knowledge.Foundations.InterventionCommutation
def setZero (_ : Bool) := false
def setOne (_ : Bool) := true
theorem constant_observation_commutes : ObservableCommute (fun _ : Bool => ()) setZero setOne := by intro s; rfl
theorem actual_interventions_do_not_commute : ¬Commute setZero setOne := by
  intro h; have he := h false; simp [setZero,setOne] at he

end

end Knowledge.Counterexamples.InformationAndInterventionOrder
