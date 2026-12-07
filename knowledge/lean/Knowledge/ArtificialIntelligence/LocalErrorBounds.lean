import Mathlib

/-!
# Indistinguishable inputs impose minimax error

Sources / inspiration: MATHLIB, NERVA-COUPLING.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.ArtificialIntelligence.LocalErrorBounds

def worstError (prediction a b : ℝ) : ℝ := max |prediction-a| |prediction-b|
theorem worst_error_lower_bound (p a b : ℝ) : |a-b|/2 ≤ worstError p a b := by
  unfold worstError; have ht : |a-b| ≤ |p-a|+|p-b| := by
    calc |a-b| = |(a-p)+(p-b)| := by congr 1; ring
         _ ≤ |a-p|+|p-b| := abs_add_le _ _
         _ = |p-a|+|p-b| := by rw [abs_sub_comm a p]
  linarith [le_max_left |p-a| |p-b|,le_max_right |p-a| |p-b|]
theorem midpoint_optimal (a b : ℝ) : worstError ((a+b)/2) a b = |a-b|/2 := by
  unfold worstError; have h₁ : (a+b)/2-a = (b-a)/2 := by ring
  have h₂ : (a+b)/2-b = (a-b)/2 := by ring
  rw [h₁,h₂,abs_div,abs_div,abs_sub_comm b a]; norm_num
theorem collision_bound (obs : S → L) (rule : L → ℝ) (target : S → ℝ) (a b : S) (h : obs a = obs b) : |target a-target b|/2 ≤ max |rule (obs a)-target a| |rule (obs b)-target b| := by rw [← h]; exact worst_error_lower_bound _ _ _
def UniformAccuracyTarget (obs : S → L) (rule : L → ℝ) (target : S → ℝ) (ε : ℝ) : Prop := ∀ s, |rule (obs s)-target s| ≤ ε

end Knowledge.ArtificialIntelligence.LocalErrorBounds
