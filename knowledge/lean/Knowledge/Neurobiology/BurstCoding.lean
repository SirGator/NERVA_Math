import Mathlib

/-!
# Burst grouping and event-count ambiguity

Sources / inspiration: MATHLIB, POLYCHRONY.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Neurobiology.BurstCoding

def spikes (bursts : List ℕ) : ℕ := bursts.sum
def groups (bursts : List ℕ) : ℕ := bursts.length
theorem split_burst_same_spikes (a b : ℕ) : spikes [a+b] = spikes [a,b] := by simp [spikes]
theorem split_burst_more_groups (a b : ℕ) : groups [a+b] < groups [a,b] := by decide
theorem burst_count_collision : ∃ a b : List ℕ, spikes a = spikes b ∧ groups a ≠ groups b := by refine ⟨[2],[1,1],by decide,by decide⟩
def burstDrive (count gain : ℝ) : ℝ := gain*count^2
theorem clustered_drive (a b g : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) : burstDrive a g+burstDrive b g < burstDrive (a+b) g := by unfold burstDrive; nlinarith [mul_pos hg (mul_pos ha hb)]
def BurstSensitiveTarget (out : List ℕ → O) : Prop := out [2] ≠ out [1,1]

end Knowledge.Neurobiology.BurstCoding
