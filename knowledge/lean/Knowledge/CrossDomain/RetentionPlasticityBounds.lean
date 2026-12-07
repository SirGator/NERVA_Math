import Mathlib

/-!
# Finite retention budgets and cumulative interference bounds

Sources / inspiration: MATHLIB, BENNA, NERVA-HORIZON, PLASTICITY.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.CrossDomain.RetentionPlasticityBounds

def Retains (read : S → ℝ) (initial final : S) (ε : ℝ) : Prop := |read initial-read final|≤ε
def PositiveGain (read : S → ℝ) (initial final : S) (δ : ℝ) : Prop := δ≤read final-read initial
def BudgetedPair (a b B : ℝ) : Prop := a+b≤B
theorem retention_composes (read : S → ℝ) (a b c : S) (ε δ : ℝ) (h : Retains read a b ε) (k : Retains read b c δ) : Retains read a c (ε+δ) := by unfold Retains at *; calc
  |read a-read c| = |(read a-read b)+(read b-read c)| := by congr 1; ring
  _ ≤ _ := le_trans (abs_add_le _ _) (add_le_add h k)
theorem full_budget_conflict (a b c d B gain : ℝ) (hf : a+b=B) (hn : BudgetedPair c d B) (hg : 0<gain) (hb : b+gain≤d) : c<a := by unfold BudgetedPair at hn; linarith
theorem gain_cost_lower_bound (a b c d B gain : ℝ) (hf : a+b=B) (hn : BudgetedPair c d B) (hg : b+gain≤d) : gain≤a-c := by unfold BudgetedPair at hn; linarith
def RetentionAndAcquisitionTarget (old newRead : S → ℝ) (initial final : S) (ε δ : ℝ) : Prop := Retains old initial final ε ∧ PositiveGain newRead initial final δ

end Knowledge.CrossDomain.RetentionPlasticityBounds
