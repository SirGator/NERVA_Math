import Mathlib
import Knowledge.Mathematics.DiscreteSensitivity
/-!
# Interaction is evidence against additive separability, not consciousness

Sources / inspiration: MATHLIB, EFFECTOME, IIT.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.CrossDomain.CausalInteractionBridge

open Knowledge.Mathematics.DiscreteSensitivity
def AdditiveSeparable (f : ℝ → ℝ → ℝ) : Prop := ∃ g h : ℝ → ℝ, ∀ x y, f x y = g x+h y
theorem separation_zero_interaction (f : ℝ → ℝ → ℝ) (h : AdditiveSeparable f) (a b : ℝ) : interaction f a b = 0 := by
  obtain ⟨g,k,h⟩ := h; unfold interaction; rw [h a b,h a 0,h 0 b,h 0 0]; ring
theorem nonzero_refutes_additive (f : ℝ → ℝ → ℝ) (a b : ℝ) (hn : interaction f a b ≠ 0) : ¬ AdditiveSeparable f := by intro h; exact hn (separation_zero_interaction f h a b)
def CausalInterventionModelTarget (f : ℝ → ℝ → ℝ) (observed : ℝ → ℝ → ℝ) : Prop := ∀ x y, observed x y = f x y

end Knowledge.CrossDomain.CausalInteractionBridge
