import Mathlib

/-!
# Reversible computation and information retention

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.ComputerScience.ReversibleTransitions

noncomputable section

def LeftRecoverable (f : S → T) : Prop := ∃ g : T → S, Function.LeftInverse g f
theorem recoverable_injective (f : S → T) (h : LeftRecoverable f) : Function.Injective f := by obtain ⟨g,hg⟩ := h; exact hg.injective
theorem collision_prevents_recovery (f : S → T) (a b : S) (h : a ≠ b) (he : f a=f b) : ¬LeftRecoverable f := by intro hr; exact h (recoverable_injective f hr he)
theorem recoverable_composition (f : S → T) (g : T → U) (hf : LeftRecoverable f) (hg : LeftRecoverable g) : LeftRecoverable (g ∘ f) := by
  obtain ⟨u,hu⟩ := hf; obtain ⟨v,hv⟩ := hg; refine ⟨u ∘ v,?_⟩; intro s; change u (v (g (f s)))=s; rw [hv,hu]

end

end Knowledge.ComputerScience.ReversibleTransitions
