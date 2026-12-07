import Mathlib

/-!
# Simplified voltage-dependent potentiation with separate traces

Sources / inspiration: MATHLIB, VOLTAGE-STDP.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.VoltageGatedPlasticity

noncomputable section

def positivePart (x : ℝ) := max 0 x
def potentiation (η pre v slow θ₁ θ₂ : ℝ) := η*pre*positivePart (v-θ₁)*positivePart (slow-θ₂)
theorem below_fast_threshold (η p v s a b : ℝ) (h : v≤a) : potentiation η p v s a b=0 := by simp [potentiation,positivePart,max_eq_left (sub_nonpos.mpr h)]
theorem below_slow_threshold (η p v s a b : ℝ) (h : s≤b) : potentiation η p v s a b=0 := by simp [potentiation,positivePart,max_eq_left (sub_nonpos.mpr h)]
theorem above_both (η p v s a b : ℝ) (hη : 0<η) (hp : 0<p) (hv : a<v) (hs : b<s) : 0<potentiation η p v s a b := by
  unfold potentiation positivePart
  rw [max_eq_right (sub_nonneg.mpr hv.le),max_eq_right (sub_nonneg.mpr hs.le)]
  exact mul_pos (mul_pos (mul_pos hη hp) (sub_pos.mpr hv)) (sub_pos.mpr hs)

end

end Knowledge.Neurobiology.VoltageGatedPlasticity
