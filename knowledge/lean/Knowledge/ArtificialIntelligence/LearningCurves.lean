import Mathlib

/-!
# Distinguish acquisition, retention and accumulated error

Sources / inspiration: MATHLIB, PLASTICITY, NERVA-HORIZON.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.ArtificialIntelligence.LearningCurves

def Gain (before after : ℝ) : ℝ := after-before
def Forgetting (peak current : ℝ) : ℝ := max 0 (peak-current)
def AcquisitionAt (score : ℕ → ℝ) (t : ℕ) (δ : ℝ) : Prop := δ ≤ Gain (score t) (score (t+1))
def RetentionAt (score : ℕ → ℝ) (t u : ℕ) (ε : ℝ) : Prop := Forgetting (score t) (score u) ≤ ε
theorem forgetting_nonneg (p c : ℝ) : 0 ≤ Forgetting p c := le_max_left _ _
theorem forgetting_zero_of_improved (p c : ℝ) (h : p ≤ c) : Forgetting p c = 0 := by unfold Forgetting; exact max_eq_left (sub_nonpos.mpr h)
theorem retention_implies_score (s : ℕ → ℝ) (t u : ℕ) (ε : ℝ) (h : RetentionAt s t u ε) : s t - ε ≤ s u := by unfold RetentionAt Forgetting at h; linarith [le_max_right (0:ℝ) (s t-s u)]
theorem gain_telescopes (a b c : ℝ) : Gain a b + Gain b c = Gain a c := by unfold Gain; ring
def LifelongLearningTarget (newScore oldScore : ℕ → ℝ) (δ ε : ℝ) : Prop := ∀ t, AcquisitionAt newScore t δ ∧ RetentionAt oldScore 0 t ε

end Knowledge.ArtificialIntelligence.LearningCurves
