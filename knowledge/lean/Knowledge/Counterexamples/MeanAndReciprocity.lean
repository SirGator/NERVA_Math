import Mathlib
import Knowledge.Consciousness.BidirectionalPerturbation

/-!
# Identical aggregate indicators, different interaction structure

Sources / inspiration: MATHLIB, PCI, IIT.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Counterexamples.MeanAndReciprocity

noncomputable section

open Knowledge.Consciousness.BidirectionalPerturbation
theorem scalar_indicator_not_reciprocity : ¬∃ f : ℝ → Prop, ∀ a b, f (totalResponse a b) ↔ reciprocal a b := by
  rintro ⟨f,h⟩; obtain ⟨he,hn,hr⟩ := same_total_different_reciprocity
  apply hn; apply (h 2 0).mp; rw [he]; exact (h 1 1).mpr hr

end

end Knowledge.Counterexamples.MeanAndReciprocity
