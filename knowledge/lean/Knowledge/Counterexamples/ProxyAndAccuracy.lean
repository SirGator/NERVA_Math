import Mathlib

/-!
# Equal aggregate accuracy with unequal task retention

Sources / inspiration: MATHLIB, PLASTICITY.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Counterexamples.ProxyAndAccuracy

noncomputable def mean (a b : ℝ) : ℝ := (a+b)/2
def Retained (a b : ℝ) : Prop := a ≤ b
theorem same_mean_different_retention : mean 1 0 = mean 0 1 ∧ Retained 1 1 ∧ ¬ Retained 1 0 := by norm_num [mean,Retained]
theorem average_can_hide_loss (a b δ : ℝ) : mean (a-δ) (b+δ) = mean a b := by unfold mean; ring
theorem improvement_can_hide_loss (a b δ : ℝ) (hδ : 0 < δ) : mean a b < mean (a-δ) (b+2*δ) ∧ ¬ Retained a (a-δ) := by unfold mean Retained; constructor <;> linarith

end Knowledge.Counterexamples.ProxyAndAccuracy
