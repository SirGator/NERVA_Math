import Mathlib

/-!
# Directional causal sensitivities versus aggregate response

Sources / inspiration: MATHLIB, IIT, PCI.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Consciousness.BidirectionalPerturbation

noncomputable section

def totalResponse (a b : ℝ) := |a|+|b|
def reciprocal (a b : ℝ) : Prop := a≠0 ∧ b≠0
theorem same_total_different_reciprocity : totalResponse 2 0=totalResponse 1 1 ∧ ¬reciprocal 2 0 ∧ reciprocal 1 1 := by norm_num [totalResponse,reciprocal]
theorem reciprocal_swap (a b : ℝ) : reciprocal a b ↔ reciprocal b a := by exact and_comm
theorem total_nonnegative (a b : ℝ) : 0≤totalResponse a b := by exact add_nonneg (abs_nonneg _) (abs_nonneg _)

end

end Knowledge.Consciousness.BidirectionalPerturbation
