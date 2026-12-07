import Mathlib
import Knowledge.Neurobiology.ShortTermPlasticity

/-!
# Distinguishing release and recovery in paired-pulse experiments

Sources / inspiration: MATHLIB, RELEASE-CODE, SHORTTERM.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Neurobiology.ReleaseRecoveryIdentifiability

noncomputable section

open Knowledge.Neurobiology.ShortTermPlasticity
def secondResponse (u r : ℝ) := release u (pulse u r 1)
theorem paired_pulse_formula (u r : ℝ) : secondResponse u r=u*(1-u+r*u) := by unfold secondResponse release pulse recover deplete; ring
theorem paired_pulse_deficit (u r : ℝ) : u-secondResponse u r=u^2*(1-r) := by rw [paired_pulse_formula]; ring
theorem paired_pulse_identifies_recovery (u r s : ℝ) (hu : u ≠ 0) (h : secondResponse u r=secondResponse u s) : r=s := by
  rw [paired_pulse_formula,paired_pulse_formula] at h
  have he : u^2*(r-s)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp he with hz|hz
  · exact False.elim ((pow_ne_zero 2 hu) hz)
  · linarith

end

end Knowledge.Neurobiology.ReleaseRecoveryIdentifiability
