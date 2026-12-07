import Mathlib

/-!
# Response compression and inhibitory gain control

Sources / inspiration: MATHLIB, INHIBITION, ZENKE.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.DivisiveInhibition

noncomputable section

noncomputable def response (x h : ℝ) : ℝ := x/(1+h)
theorem positive_denominator (h : ℝ) (hh : 0≤h) : 0<1+h := by linarith
theorem zero_input (h : ℝ) : response 0 h=0 := by simp [response]
theorem positive_response (x h : ℝ) (hx : 0<x) (hh : 0≤h) : 0<response x h := by exact div_pos hx (positive_denominator h hh)
theorem stronger_inhibition (x h k : ℝ) (hx : 0≤x) (hh : 0≤h) (hk : h≤k) : response x k≤response x h := by
  unfold response; apply (div_le_div_iff₀ (by linarith : 0<1+k) (positive_denominator h hh)).2; nlinarith [mul_nonneg hx (sub_nonneg.mpr hk)]
theorem preserve_order (x y h : ℝ) (hh : 0≤h) (hxy : x<y) : response x h<response y h := by exact (div_lt_div_iff_of_pos_right (positive_denominator h hh)).2 hxy

end

end Knowledge.Neurobiology.DivisiveInhibition
