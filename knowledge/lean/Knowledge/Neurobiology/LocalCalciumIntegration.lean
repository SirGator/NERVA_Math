import Mathlib

/-!
# Calcium accumulation under repeated impulses and threshold saturation

Sources / inspiration: MATHLIB, VOLTAGE-STDP.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Neurobiology.LocalCalciumIntegration

noncomputable section

def calciumStep (ρ c u : ℝ) := ρ*c+u
def twoPulses (ρ c u v : ℝ) := calciumStep ρ (calciumStep ρ c u) v
theorem two_pulse_formula (ρ c u v : ℝ) : twoPulses ρ c u v=ρ^2*c+ρ*u+v := by unfold twoPulses calciumStep; ring
theorem pulse_order_difference (ρ c u v : ℝ) : twoPulses ρ c u v-twoPulses ρ c v u=(1-ρ)*(v-u) := by rw [two_pulse_formula,two_pulse_formula]; ring
theorem bounded_calcium (ρ c u B : ℝ) (hρ : 0 ≤ ρ) (hc : c ≤ B) (hu : u ≤ (1-ρ)*B) : calciumStep ρ c u ≤ B := by
  unfold calciumStep; nlinarith [mul_le_mul_of_nonneg_left hc hρ]
def CalciumOrderHypothesis (gate : ℝ → Bool) (ρ c u v : ℝ) : Prop := gate (twoPulses ρ c u v) ≠ gate (twoPulses ρ c v u)

end

end Knowledge.Neurobiology.LocalCalciumIntegration
