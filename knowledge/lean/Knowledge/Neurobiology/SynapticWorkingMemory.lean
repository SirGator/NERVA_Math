import Mathlib

/-!
# Facilitation as a latent state for transient recall

Sources / inspiration: MATHLIB, SYNAPTIC-WM, SHORTTERM.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.SynapticWorkingMemory

noncomputable section

def decay (ρ u base : ℝ) : ℝ := base+ρ*(u-base)
def recall (u x : ℝ) : ℝ := u*x
theorem no_cue_silent (u : ℝ) : recall u 0=0 := by simp [recall]
theorem cue_reveals (u v x : ℝ) (hu : u≠v) (hx : x≠0) : recall u x≠recall v x := by unfold recall; exact fun h => hu ((mul_right_cancel₀ hx) h)
theorem decay_difference (ρ u v base : ℝ) : decay ρ u base-decay ρ v base=ρ*(u-v) := by unfold decay; ring
theorem baseline_fixed (ρ base : ℝ) : decay ρ base base=base := by simp [decay]
def LatentMemoryTarget (ρ base u v ε : ℝ) (n : ℕ) : Prop := ε≤|ρ^n*(u-v)|

end

end Knowledge.Neurobiology.SynapticWorkingMemory
