import Mathlib

/-!
# Developmental growth and pruning hysteresis

Sources / inspiration: MATHLIB, CONNECTOME, NERVA-DEFERRED.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.DevelopmentalPruning

noncomputable def edgeStep (born : Bool) (evidence low high : ℝ) : Bool := if born then decide (low≤evidence) else decide (high≤evidence)
def HysteresisBand (evidence low high : ℝ) : Prop := low≤evidence ∧ evidence<high
theorem low_high_existing (e l h : ℝ) (he : l≤e) : edgeStep true e l h=true := by simp [edgeStep,he]
theorem below_high_no_birth (e l h : ℝ) (he : e<h) : edgeStep false e l h=false := by simp [edgeStep,not_le.mpr he]
theorem above_high_birth (e l h : ℝ) (he : h≤e) : edgeStep false e l h=true := by simp [edgeStep,he]
theorem below_low_prune (e l h : ℝ) (he : e<l) : edgeStep true e l h=false := by simp [edgeStep,not_le.mpr he]
theorem hysteresis_retains_history (e l h : ℝ) (he : HysteresisBand e l h) (s : Bool) : edgeStep s e l h=s := by cases s <;> simp [edgeStep,he.1,not_le.mpr he.2]
def TaskIndependentStructuralSelectionTarget (observe : S → ℝ) (desired : S → Bool) (low high : ℝ) : Prop := ∀ s, edgeStep false (observe s) low high=desired s

end Knowledge.Neurobiology.DevelopmentalPruning
