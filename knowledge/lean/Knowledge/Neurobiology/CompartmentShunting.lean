import Mathlib

/-!
# Conductance-weighted equilibrium and shunting of small signals

Sources / inspiration: MATHLIB, INHIBITION.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.CompartmentShunting

noncomputable section

def equilibrium (gL gS EL ES : ℝ) := (gL*EL+gS*ES)/(gL+gS)
theorem equal_reversal (gL gS E : ℝ) (h : gL+gS≠0) : equilibrium gL gS E E=E := by unfold equilibrium; field_simp [h] <;> ring
theorem deviation (gL gS EL ES : ℝ) (h : gL+gS≠0) : equilibrium gL gS EL ES-EL=gS*(ES-EL)/(gL+gS) := by unfold equilibrium; field_simp [h]; ring
theorem attenuation (gL gS : ℝ) (hL : 0<gL) (hS : 0≤gS) : gL/(gL+gS)≤1 := by apply (div_le_iff₀ (by linarith : 0<gL+gS)).mpr; linarith

end

end Knowledge.Neurobiology.CompartmentShunting
