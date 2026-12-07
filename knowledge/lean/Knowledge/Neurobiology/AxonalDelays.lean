import Mathlib

/-!
# Causal delays and coincidence windows

Sources / inspiration: MATHLIB, STDP, NERVA-CORE.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.AxonalDelays

def arrival (spike delay : ℕ) : ℕ := spike+delay
def Coincident (a b window : ℕ) : Prop := a≤b+window ∧ b≤a+window
def delayDifference (a b : ℕ) : ℤ := (a:ℤ)-(b:ℤ)
theorem arrival_not_before (t d : ℕ) : t≤arrival t d := by unfold arrival; omega
theorem common_delay_preserves (a b d w : ℕ) : Coincident (arrival a d) (arrival b d) w ↔ Coincident a b w := by unfold Coincident arrival; omega
theorem exact_coincidence_zero (a b : ℕ) : Coincident a b 0 ↔ a=b := by unfold Coincident; omega
theorem longer_delay_changes_order (a b da db : ℕ) (h : b+db<a+da) : arrival b db<arrival a da := h
theorem delay_difference_shift (a b d : ℕ) : delayDifference (arrival a d) (arrival b d)=delayDifference a b := by unfold delayDifference arrival; push_cast; ring
def LearnedTemporalAlignmentTarget (a b da db window : ℕ) : Prop := Coincident (arrival a da) (arrival b db) window

end Knowledge.Neurobiology.AxonalDelays
