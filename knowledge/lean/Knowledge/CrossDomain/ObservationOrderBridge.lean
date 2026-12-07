import Mathlib
import Knowledge.Neurobiology.LocalCalciumIntegration
import Knowledge.ComputerScience.CommutativeEventUpdates

/-!
# Observable effects of event order in a calcium integrator

Sources / inspiration: MATHLIB, VOLTAGE-STDP.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.CrossDomain.ObservationOrderBridge

noncomputable section

open Knowledge.Neurobiology.LocalCalciumIntegration
open Knowledge.ComputerScience.CommutativeEventUpdates
theorem distinct_pulses_not_independent (ρ u v : ℝ) (hρ : ρ≠1) (huv : u≠v) : ¬Independent (calciumStep ρ) u v := by
  intro h
  have he : twoPulses ρ 0 u v-twoPulses ρ 0 v u=0 := sub_eq_zero.mpr (h 0)
  rw [pulse_order_difference] at he
  rcases mul_eq_zero.mp he with hz|hz
  · exact hρ (by linarith)
  · exact huv (by linarith)

end

end Knowledge.CrossDomain.ObservationOrderBridge
