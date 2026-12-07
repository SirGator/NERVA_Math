import Mathlib

/-!
# Excitability as a local allocation bias, not a memory label

Sources / inspiration: MATHLIB, ENGRAM, ZENKE.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.IntrinsicExcitability

def score (synaptic intrinsic : ℝ) : ℝ := synaptic+intrinsic
def recruited (synaptic intrinsic threshold : ℝ) : Prop := threshold ≤ score synaptic intrinsic
def excitabilityStep (ρ x drive : ℝ) : ℝ := ρ*x+drive
theorem increased_excitability_monotone (s x y θ : ℝ) (h : x ≤ y) (hx : recruited s x θ) : recruited s y θ := by unfold recruited score at *; linarith
theorem equal_input_allocation (s a b : ℝ) : score s a-score s b=a-b := by unfold score; ring
theorem allocation_threshold_gap (s a b θ : ℝ) (ha : recruited s a θ) (hb : ¬ recruited s b θ) : b<a := by unfold recruited score at *; linarith
theorem no_drive_decay (ρ x : ℝ) : excitabilityStep ρ x 0=ρ*x := by simp [excitabilityStep]
def DistinctEngramAllocationTarget (recruit : H → I → Prop) (a b : H) : Prop := (∃ i, recruit a i) ∧ (∃ i, recruit b i) ∧ ∀ i, ¬ (recruit a i ∧ recruit b i)

end Knowledge.Neurobiology.IntrinsicExcitability
