import Mathlib

/-!
# Coincidence windows, delays and pathway specificity

Sources / inspiration: MATHLIB, STDP, NERVA-CORE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.TemporalCoincidence

def arrival (spike delay : ℕ) : ℕ := spike+delay
def Coincident (a b window : ℕ) : Prop := a ≤ b+window ∧ b ≤ a+window
theorem coincidence_symm (a b w : ℕ) (h : Coincident a b w) : Coincident b a w := ⟨h.2,h.1⟩
theorem coincidence_monotone (a b w v : ℕ) (h : Coincident a b w) (hw : w ≤ v) : Coincident a b v := by unfold Coincident at *; omega
theorem equal_arrival (a b d e : ℕ) (h : a+d=b+e) : Coincident (arrival a d) (arrival b e) 0 := by unfold Coincident arrival; omega
theorem delay_can_break_coincidence (t w : ℕ) : ¬ Coincident (arrival t 0) (arrival t (w+1)) w := by unfold Coincident arrival; omega
def DelayAlignmentTarget (a b d e window : ℕ) : Prop := Coincident (arrival a d) (arrival b e) window

end Knowledge.Neurobiology.TemporalCoincidence
