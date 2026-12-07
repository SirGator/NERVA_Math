import Mathlib

/-!
# Resource depletion, recovery and release probability toy model

Sources / inspiration: SHORTTERM, STDP.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.ShortTermPlasticity

def release (u x : ℝ) : ℝ := u*x
def deplete (u x : ℝ) : ℝ := (1-u)*x
def recover (r x : ℝ) : ℝ := x+r*(1-x)
def pulse (u r x : ℝ) : ℝ := recover r (deplete u x)
def facilitate (f u : ℝ) : ℝ := u+f*(1-u)

theorem release_conservation (u x : ℝ) : release u x+deplete u x = x := by unfold release deplete; ring
theorem release_nonnegative (u x : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x) : 0 ≤ release u x := mul_nonneg hu hx
theorem depletion_nonnegative (u x : ℝ) (hu : u ≤ 1) (hx : 0 ≤ x) : 0 ≤ deplete u x := mul_nonneg (sub_nonneg.mpr hu) hx
theorem depletion_le (u x : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x) : deplete u x ≤ x := by unfold deplete; nlinarith [mul_nonneg hu hx]
theorem recovery_increases (r x : ℝ) (hr : 0 ≤ r) (hx : x ≤ 1) : x ≤ recover r x := by unfold recover; linarith [mul_nonneg hr (sub_nonneg.mpr hx)]
theorem recovery_full (x : ℝ) : recover 1 x = 1 := by unfold recover; ring
theorem pulse_affine (u r x : ℝ) : pulse u r x = r+(1-r)*(1-u)*x := by unfold pulse recover deplete; ring
theorem pulse_fixed (u r : ℝ) (h : 1-(1-r)*(1-u) ≠ 0) : pulse u r (r/(1-(1-r)*(1-u))) = r/(1-(1-r)*(1-u)) := by rw [pulse_affine]; field_simp [h] <;> ring
theorem facilitation_bounds (f u : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : u ≤ facilitate f u ∧ facilitate f u ≤ 1 := by
  unfold facilitate; constructor <;> nlinarith [mul_nonneg hf0 (sub_nonneg.mpr hu1),mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hu1)]
def FrequencyDependentTransmissionHypothesis (low high : ℝ) : Prop := low ≠ high

end Knowledge.Neurobiology.ShortTermPlasticity
