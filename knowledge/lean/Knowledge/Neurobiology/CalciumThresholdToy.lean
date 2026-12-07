import Mathlib

/-!
# Two-threshold plasticity with a neutral interval

Sources / inspiration: MATHLIB, STDP, DENDRITES.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.CalciumThresholdToy

noncomputable section

def plasticity (lo hi c depression potentiation : ℝ) : ℝ := if hi≤c then potentiation else if lo≤c then depression else 0
theorem below_threshold (lo hi c d p : ℝ) (hlo : c<lo) (hhi : lo≤hi) : plasticity lo hi c d p=0 := by simp [plasticity,not_le.mpr hlo,not_le.mpr (lt_of_lt_of_le hlo hhi)]
theorem depression_band (lo hi c d p : ℝ) (hlo : lo≤c) (hhi : c<hi) : plasticity lo hi c d p=d := by simp [plasticity,not_le.mpr hhi,hlo]
theorem potentiation_band (lo hi c d p : ℝ) (h : hi≤c) : plasticity lo hi c d p=p := by simp [plasticity,h]
def LocalThresholdAdaptationTarget (threshold : H → ℝ) (calcium : H → ℝ) : Prop := ∃ a b, calcium a=calcium b ∧ threshold a<calcium a ∧ calcium b<threshold b

end

end Knowledge.Neurobiology.CalciumThresholdToy
