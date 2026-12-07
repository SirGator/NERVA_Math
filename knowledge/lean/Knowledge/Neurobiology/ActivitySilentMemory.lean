import Mathlib

/-!
# Latent storage and cue-dependent readout

Sources / inspiration: MATHLIB, SHORTTERM, BENNA.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.ActivitySilentMemory

def read (cue latent : ℝ) : ℝ := cue*latent
def decayStep (ρ latent : ℝ) : ℝ := ρ*latent
theorem no_cue_silent (m : ℝ) : read 0 m = 0 := by simp [read]
theorem cue_recovers (m : ℝ) : read 1 m = m := by simp [read]
theorem silent_does_not_imply_equal_memory (a b : ℝ) (h : a ≠ b) : read 0 a = read 0 b ∧ read 1 a ≠ read 1 b := by simp [read,h]
theorem recovery_after_decay (ρ m : ℝ) : read 1 (decayStep ρ m) = ρ*m := by simp [read,decayStep]
theorem cue_gain (c a b : ℝ) : read c a-read c b = c*(a-b) := by unfold read; ring
def LatentRecallTarget (ρ a b cue δ : ℝ) : Prop := δ ≤ |read cue (decayStep ρ a)-read cue (decayStep ρ b)|

end Knowledge.Neurobiology.ActivitySilentMemory
