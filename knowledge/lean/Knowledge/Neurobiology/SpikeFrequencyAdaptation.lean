import Mathlib

/-!
# Activity-dependent intrinsic adaptation

Sources / inspiration: MATHLIB, ZENKE, DEGENERACY.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.SpikeFrequencyAdaptation

def adaptationStep (ρ κ a spike : ℝ) : ℝ := ρ*a+κ*spike
def effectiveDrive (input a : ℝ) : ℝ := input-a
theorem adaptation_nonneg (ρ κ a s : ℝ) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hs : 0 ≤ s) : 0 ≤ adaptationStep ρ κ a s := by unfold adaptationStep; positivity
theorem spike_increases_adaptation (ρ κ a : ℝ) (hκ : 0 < κ) : adaptationStep ρ κ a 0 < adaptationStep ρ κ a 1 := by unfold adaptationStep; linarith
theorem adaptation_reduces_drive (i a b : ℝ) (h : a ≤ b) : effectiveDrive i b ≤ effectiveDrive i a := by unfold effectiveDrive; linarith
theorem silence_relaxation (ρ a : ℝ) (hρ : ρ ≤ 1) (ha : 0 ≤ a) : adaptationStep ρ 0 a 0 ≤ a := by unfold adaptationStep; nlinarith
theorem constant_drive_fixed (ρ κ s a : ℝ) (h : (1-ρ)*a = κ*s) : adaptationStep ρ κ a s = a := by unfold adaptationStep; linarith
def AdaptationStabilityTarget (ρ κ bound : ℝ) : Prop := ∀ a s, 0 ≤ a → a ≤ bound → 0 ≤ s → s ≤ 1 → adaptationStep ρ κ a s ≤ bound

end Knowledge.Neurobiology.SpikeFrequencyAdaptation
