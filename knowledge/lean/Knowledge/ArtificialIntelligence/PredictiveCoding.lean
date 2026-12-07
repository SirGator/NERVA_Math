import Mathlib

/-!
# Local residuals and scalar predictive coding toy models

Sources / inspiration: PREDICTIVE, NERVA-FRAME.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ArtificialIntelligence.PredictiveCoding

def prediction (w x : ℝ) : ℝ := w*x
def residual (w x y : ℝ) : ℝ := y-prediction w x
def localUpdate (η w x y : ℝ) : ℝ := w+η*x*residual w x y
def loss (w x y : ℝ) : ℝ := (residual w x y)^2
def hierarchyResidual (lower higher coupling : ℝ) : ℝ := lower-coupling*higher

theorem residual_update (η w x y : ℝ) : residual (localUpdate η w x y) x y = (1-η*x^2)*residual w x y := by unfold residual localUpdate prediction; ring
theorem perfect_fixed (η w x y : ℝ) (h : residual w x y = 0) : localUpdate η w x y = w := by simp [localUpdate,h]
theorem zero_input_no_update (η w y : ℝ) : localUpdate η w 0 y = w := by simp [localUpdate]
theorem loss_update (η w x y : ℝ) : loss (localUpdate η w x y) x y = (1-η*x^2)^2*loss w x y := by unfold loss; rw [residual_update]; ring
theorem loss_nonincrease (η w x y : ℝ) (h0 : 0 ≤ η*x^2) (h2 : η*x^2 ≤ 2) : loss (localUpdate η w x y) x y ≤ loss w x y := by
  rw [loss_update]
  have h : (1-η*x^2)^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h2)]
  exact mul_le_of_le_one_left (sq_nonneg _) h
def EndogenousResidualTarget (actual predicted internal : S → ℝ) : Prop := ∀ s, internal s = actual s-predicted s

end Knowledge.ArtificialIntelligence.PredictiveCoding
