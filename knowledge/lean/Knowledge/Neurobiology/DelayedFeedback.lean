import Mathlib

/-!
# Feedback delay and alternating error modes

Sources / inspiration: MATHLIB, ZENKE, COMPENSATION.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.DelayedFeedback

def step (k : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := (s.1-k*s.2,s.1)
theorem first_step (k x y : ℝ) : (step k (x,y)).1=x-k*y := rfl
theorem second_step (k x y : ℝ) : (step k (step k (x,y))).1=(1-k)*x-k*y := by unfold step; ring
theorem identical_current_different_past (k x a b : ℝ) (h : k*(a-b) ≠ 0) : (step k (x,a)).1 ≠ (step k (x,b)).1 := by unfold step; intro he; apply h; nlinarith
theorem zero_gain_freezes (x y : ℝ) : step 0 (x,y)=(x,x) := by simp [step]
def DelayedStabilityTarget (k B : ℝ) : Prop := ∀ x y, |x|≤B → |y|≤B → |(step k (x,y)).1|≤B

end Knowledge.Neurobiology.DelayedFeedback
