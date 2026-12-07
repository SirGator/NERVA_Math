import Mathlib

/-!
# BCM-inspired sliding threshold and selectivity

Sources / inspiration: TRIPLET, ZENKE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.SlidingThresholdBCM

def drive (x y θ : ℝ) : ℝ := x*y*(y-θ)
def thresholdStep (α θ y : ℝ) : ℝ := (1-α)*θ+α*y^2
theorem depression (x y θ : ℝ) (hx : 0 < x) (hy : 0 < y) (h : y < θ) : drive x y θ < 0 := mul_neg_of_pos_of_neg (mul_pos hx hy) (sub_neg.mpr h)
theorem potentiation (x y θ : ℝ) (hx : 0 < x) (hy : 0 < y) (h : θ < y) : 0 < drive x y θ := mul_pos (mul_pos hx hy) (sub_pos.mpr h)
theorem at_threshold (x y : ℝ) : drive x y y = 0 := by simp [drive]
theorem threshold_fixed (α y : ℝ) : thresholdStep α (y^2) y = y^2 := by unfold thresholdStep; ring
theorem threshold_error (α θ y : ℝ) : thresholdStep α θ y-y^2 = (1-α)*(θ-y^2) := by unfold thresholdStep; ring
theorem threshold_nonneg (α θ y : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1) (hθ : 0 ≤ θ) : 0 ≤ thresholdStep α θ y := by unfold thresholdStep; positivity
def SelectivePlasticityTarget (θ y₁ y₂ : ℝ) : Prop := 0 < y₁ ∧ y₁ < θ ∧ θ < y₂

end Knowledge.Neurobiology.SlidingThresholdBCM
