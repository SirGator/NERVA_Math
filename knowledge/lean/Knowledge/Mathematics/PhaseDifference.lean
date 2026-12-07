import Mathlib

/-!
# Circular phase offsets and synchrony limitations

Sources / inspiration: MATHLIB, POLYCHRONY.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Mathematics.PhaseDifference

def offset (a b : ℝ) : ℝ := b-a
def align (t delay : ℝ) : ℝ := t+delay
theorem common_shift (a b c : ℝ) : offset (a+c) (b+c) = offset a b := by unfold offset; ring
theorem delay_compensation (a b d : ℝ) : align a (d+b-a) = align b d := by unfold align; ring
theorem aligned_different_emission (a b d e : ℝ) (h : align a d = align b e) : b-a = d-e := by unfold align at h; linarith
def PhaseLocked (ω₁ ω₂ : ℝ) : Prop := ω₁ = ω₂
def PhaseLockingTarget (phase₁ phase₂ : ℕ → ℝ) (δ : ℝ) : Prop := ∀ t, |phase₁ t-phase₂ t| ≤ δ

end Knowledge.Mathematics.PhaseDifference
