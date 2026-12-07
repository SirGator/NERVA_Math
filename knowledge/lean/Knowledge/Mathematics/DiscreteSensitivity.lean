import Mathlib

/-!
# Finite difference, superposition and nonlinear interaction

Sources / inspiration: MATHLIB, EFFECTOME.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Mathematics.DiscreteSensitivity

def interaction (f : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ := f a b - f a 0 - f 0 b + f 0 0
theorem additive_zero (g h : ℝ → ℝ) (a b : ℝ) : interaction (fun x y => g x+h y) a b = 0 := by unfold interaction; ring
theorem bilinear_interaction (k a b : ℝ) : interaction (fun x y => k*x*y) a b = k*a*b := by unfold interaction; ring
theorem one_input_zero (f : ℝ → ℝ → ℝ) (a : ℝ) : interaction f a 0 = 0 := by unfold interaction; ring
theorem constant_shift (f : ℝ → ℝ → ℝ) (c a b : ℝ) : interaction (fun x y => f x y+c) a b = interaction f a b := by unfold interaction; ring
def InteractionDetectableTarget (f : ℝ → ℝ → ℝ) : Prop := ∃ a b, interaction f a b ≠ 0

end Knowledge.Mathematics.DiscreteSensitivity
