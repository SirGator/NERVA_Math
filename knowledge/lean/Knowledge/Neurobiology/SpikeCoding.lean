import Mathlib

/-!
# Spike count versus timing, finite coincidence and readout

Sources / inspiration: STDP, SHORTTERM, NERVA-CORE.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.SpikeCoding

def spikeCount (xs : List Bool) : ℕ := (xs.filter id).length
def timedTrace (ρ : ℝ) (xs : List Bool) : ℝ := xs.foldl (fun x b => ρ*x+(if b then 1 else 0)) 0
def rateEquivalent (a b : List Bool) : Prop := spikeCount a = spikeCount b ∧ a.length = b.length
def timingSensitive (f : List Bool → Y) : Prop := ∃ a b, rateEquivalent a b ∧ f a ≠ f b

theorem count_append (a b : List Bool) : spikeCount (a++b) = spikeCount a+spikeCount b := by simp [spikeCount,List.filter_append]
theorem same_count_examples : rateEquivalent [true,false] [false,true] := by decide
theorem early_spike (ρ : ℝ) : timedTrace ρ [true,false] = ρ := by simp [timedTrace]
theorem late_spike (ρ : ℝ) : timedTrace ρ [false,true] = 1 := by simp [timedTrace]
theorem timing_matters (ρ : ℝ) (h : ρ ≠ 1) : timingSensitive (timedTrace ρ) := by exact ⟨[true,false],[false,true],same_count_examples,by rwa [early_spike,late_spike]⟩
theorem count_only_cannot_be_timing_sensitive (f : ℕ → Y) : ¬ timingSensitive (fun xs => f (spikeCount xs)) := by rintro ⟨a,b,h,hn⟩; exact hn (congrArg f h.1)

end Knowledge.Neurobiology.SpikeCoding
