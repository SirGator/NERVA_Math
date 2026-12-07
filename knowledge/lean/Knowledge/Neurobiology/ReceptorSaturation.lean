import Mathlib

/-!
# Saturating response and incremental gain of a receptor toy model

Sources / inspiration: MATHLIB, DENDRITES.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.ReceptorSaturation

noncomputable def response (k c : ℝ) : ℝ := c/(k+c)
theorem zero_concentration (k : ℝ) : response k 0=0 := by simp [response]
theorem half_saturation (k : ℝ) (hk : k ≠ 0) : response k k = 1 / 2 := by
  unfold response
  have h : k + k ≠ 0 := by
    intro hz
    apply hk
    linarith
  field_simp [h] <;> ring
theorem bounded_response (k c : ℝ) (hk : 0<k) (hc : 0≤c) : response k c ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0<k+c := by linarith
  constructor
  · exact div_nonneg hc hp.le
  · exact (div_le_iff₀ hp).2 (by linarith)
theorem incremental_gain (k c d : ℝ) (h₁ : k + c ≠ 0) (h₂ : k + c + d ≠ 0) :
    response k (c + d) - response k c = k * d / ((k + c + d) * (k + c)) := by
  unfold response
  have h₃ : k + (c + d) ≠ 0 := by simpa [add_assoc] using h₂
  field_simp [h₁, h₂, h₃] <;> ring
def UnsaturatedOperatingTarget (k c margin : ℝ) : Prop := response k c ≤ 1-margin

end Knowledge.Neurobiology.ReceptorSaturation
