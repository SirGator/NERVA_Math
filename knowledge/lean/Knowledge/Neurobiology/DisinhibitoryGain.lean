import Mathlib

/-!
# Two inhibitory stages and disinhibitory threshold effects

Sources / inspiration: MATHLIB, DISINHIBITION, INHIBITION.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.DisinhibitoryGain

noncomputable section

def inhibitory (b g m : ℝ) := max 0 (b-g*m)
def output (b g m x : ℝ) := max 0 (x-inhibitory b g m)
theorem inhibition_decreases (b g m n : ℝ) (hg : 0 ≤ g) (hm : m ≤ n) : inhibitory b g n ≤ inhibitory b g m := by
  unfold inhibitory; exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left hm hg) b)
theorem disinhibition_increases_output (b g m n x : ℝ) (hg : 0 ≤ g) (hm : m ≤ n) : output b g m x ≤ output b g n x := by unfold output; exact max_le_max le_rfl (sub_le_sub_left (inhibition_decreases b g m n hg hm) x)
theorem full_release (b g m x : ℝ) (h : b ≤ g*m) : output b g m x=max 0 x := by simp [output,inhibitory,max_eq_left (show b-g*m≤0 by linarith)]
theorem release_witness : output 2 1 0 1=0 ∧ output 2 1 2 1=1 := by norm_num [output,inhibitory]

end

end Knowledge.Neurobiology.DisinhibitoryGain
