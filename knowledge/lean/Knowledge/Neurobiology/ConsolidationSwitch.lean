import Mathlib

/-!
# Bistable local stabilization with hysteresis

Sources / inspiration: MATHLIB, BENNA, TAGGING.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.ConsolidationSwitch

noncomputable def switch (low high evidence : ℝ) (stable : Bool) : Bool := if evidence ≥ high then true else if evidence ≤ low then false else stable
theorem above_high (l h e : ℝ) (s : Bool) (he : h ≤ e) : switch l h e s = true := by simp [switch,he]
theorem below_low (l h e : ℝ) (s : Bool) (hl : l < h) (he : e ≤ l) : switch l h e s = false := by have hn : ¬ h ≤ e := by linarith; simp [switch,hn,he]
theorem middle_retains (l h e : ℝ) (s : Bool) (hl : l < e) (hh : e < h) : switch l h e s = s := by simp [switch,not_le.mpr hh,not_le.mpr hl]
theorem same_input_two_stable_states (l h e : ℝ) (hl : l < e) (hh : e < h) : switch l h e true ≠ switch l h e false := by rw [middle_retains l h e true hl hh,middle_retains l h e false hl hh]; decide
def ConsolidationThresholdTarget (l h : ℝ) : Prop := ∃ e, l < e ∧ e < h

end Knowledge.Neurobiology.ConsolidationSwitch
