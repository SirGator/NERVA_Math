import Mathlib

/-!
# Adaptive thresholds and plasticity history

Sources / inspiration: STDP, ZENKE, BENNA.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.Metaplasticity

def thresholdStep (α θ activity : ℝ) : ℝ := (1-α)*θ+α*activity
def bcmPressure (pre post θ : ℝ) : ℝ := pre*post*(post-θ)
def modulatedRate (η m : ℝ) : ℝ := η*m
def weightStep (η m w pressure : ℝ) : ℝ := w+modulatedRate η m*pressure

theorem threshold_constant (α x : ℝ) : thresholdStep α x x = x := by unfold thresholdStep; ring
theorem threshold_difference (α θ x : ℝ) : thresholdStep α θ x-x = (1-α)*(θ-x) := by unfold thresholdStep; ring
theorem bcm_above_positive (pre post θ : ℝ) (hp : 0 < pre) (hq : 0 < post) (h : θ < post) : 0 < bcmPressure pre post θ := mul_pos (mul_pos hp hq) (sub_pos.mpr h)
theorem bcm_below_negative (pre post θ : ℝ) (hp : 0 < pre) (hq : 0 < post) (h : post < θ) : bcmPressure pre post θ < 0 := mul_neg_of_pos_of_neg (mul_pos hp hq) (sub_neg.mpr h)
theorem threshold_higher_less_pressure (pre post a b : ℝ) (hp : 0 ≤ pre) (hq : 0 ≤ post) (h : a ≤ b) : bcmPressure pre post b ≤ bcmPressure pre post a := by unfold bcmPressure; exact mul_le_mul_of_nonneg_left (sub_le_sub_left h post) (mul_nonneg hp hq)
theorem modulation_freeze (η w p : ℝ) : weightStep η 0 w p = w := by simp [weightStep,modulatedRate]
def ActivityDependentThresholdBenefitHypothesis (fixed adaptive : ℝ) : Prop := fixed < adaptive

end Knowledge.Neurobiology.Metaplasticity
