import Mathlib

/-!
# Closed-loop activity correction using a plastic inhibitory controller

Sources / inspiration: MATHLIB, INHIBITION, ZENKE.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Neurobiology.AdaptiveInhibitionFeedback

noncomputable section

def activity (drive inhibition : ℝ) := drive-inhibition
def inhibitStep (η target drive inhibition : ℝ) := inhibition+η*(activity drive inhibition-target)
theorem closed_loop_error (η t d i : ℝ) : activity d (inhibitStep η t d i)-t=(1-η)*(activity d i-t) := by unfold activity inhibitStep; ring
theorem exact_correction (t d i : ℝ) : activity d (inhibitStep 1 t d i)=t := by unfold activity inhibitStep; ring
theorem fixed_point (η t d i : ℝ) (hη : η≠0) (hi : inhibitStep η t d i=i) : activity d i=t := by
  unfold inhibitStep at hi
  have he : η*(activity d i-t)=0 := by linarith
  rcases mul_eq_zero.mp he with hz|hz
  · exact False.elim (hη hz)
  · linarith

end

end Knowledge.Neurobiology.AdaptiveInhibitionFeedback
