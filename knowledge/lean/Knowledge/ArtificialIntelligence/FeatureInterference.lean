import Mathlib

/-!
# Shared feature updates and interference in linear scores

Sources / inspiration: MATHLIB, PLASTICITY.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.ArtificialIntelligence.FeatureInterference

def score (w₁ w₂ x₁ x₂ : ℝ) : ℝ := w₁*x₁+w₂*x₂
def overlap (x₁ x₂ y₁ y₂ : ℝ) : ℝ := x₁*y₁+x₂*y₂
theorem update_effect (w₁ w₂ x₁ x₂ y₁ y₂ η : ℝ) : score (w₁+η*x₁) (w₂+η*x₂) y₁ y₂ - score w₁ w₂ y₁ y₂ = η*overlap x₁ x₂ y₁ y₂ := by unfold score overlap; ring
theorem orthogonal_update_preserves (w₁ w₂ x₁ x₂ y₁ y₂ η : ℝ) (h : overlap x₁ x₂ y₁ y₂ = 0) : score (w₁+η*x₁) (w₂+η*x₂) y₁ y₂ = score w₁ w₂ y₁ y₂ := by
  have he := update_effect w₁ w₂ x₁ x₂ y₁ y₂ η; rw [h,mul_zero] at he; linarith
theorem self_overlap (x₁ x₂ : ℝ) : 0 ≤ overlap x₁ x₂ x₁ x₂ := by unfold overlap; nlinarith [sq_nonneg x₁,sq_nonneg x₂]
def EmergentOrthogonalityTarget (rep : X → ℝ × ℝ) : Prop := ∀ x y, x ≠ y → overlap (rep x).1 (rep x).2 (rep y).1 (rep y).2 = 0

end Knowledge.ArtificialIntelligence.FeatureInterference
