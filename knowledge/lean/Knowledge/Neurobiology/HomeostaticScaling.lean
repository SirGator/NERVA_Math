import Mathlib

/-!
# Multiplicative synaptic scaling and relative structure

Sources / inspiration: MATHLIB, ZENKE, DEGENERACY.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.HomeostaticScaling

def scaled (g : ℝ) (w : I → ℝ) : I → ℝ := fun i => g*w i
theorem scaling_preserves_order (g : ℝ) (w : I → ℝ) (i j : I) (hg : 0 < g) (h : w i < w j) : scaled g w i < scaled g w j := mul_lt_mul_of_pos_left h hg
theorem scaling_preserves_ratio (g : ℝ) (w : I → ℝ) (i j : I) (hg : g ≠ 0) (hj : w j ≠ 0) : scaled g w i/scaled g w j = w i/w j := by unfold scaled; field_simp
theorem scaling_composes (a b : ℝ) (w : I → ℝ) : scaled a (scaled b w) = scaled (a*b) w := by funext i; unfold scaled; ring
theorem zero_scaling_erases (w v : I → ℝ) : scaled 0 w = scaled 0 v := by funext i; simp [scaled]
def ScalingPreservesRecallTarget (g : ℝ) (w : I → ℝ) (read : (I → ℝ) → Y) : Prop := read (scaled g w) = read w

end Knowledge.Neurobiology.HomeostaticScaling
