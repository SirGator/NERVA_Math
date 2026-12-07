import Mathlib

/-!
# Composition of verified subgoal transitions

Sources / inspiration: MATHLIB, LEGG.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Intelligence.HierarchicalOptionSemantics

noncomputable section

def Reaches (f : S → S) (pre post : S → Prop) : Prop := ∀ s, pre s → post (f s)
theorem compose_subgoals (f g : S → S) (P Q R : S → Prop) (hf : Reaches f P Q) (hg : Reaches g Q R) : Reaches (g ∘ f) P R := by intro s hs; exact hg _ (hf s hs)
theorem strengthen_precondition (f : S → S) (P Q R : S → Prop) (h : ∀ s,P s→Q s) (hf : Reaches f Q R) : Reaches f P R := by intro s hs; exact hf s (h s hs)
theorem weaken_postcondition (f : S → S) (P Q R : S → Prop) (hf : Reaches f P Q) (h : ∀ s,Q s→R s) : Reaches f P R := by intro s hs; exact h _ (hf s hs)

end

end Knowledge.Intelligence.HierarchicalOptionSemantics
