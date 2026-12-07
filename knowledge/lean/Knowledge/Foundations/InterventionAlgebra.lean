import Mathlib

/-!
# Composition and commutation of interventions

Sources / inspiration: MATHLIB, EFFECTOME.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Foundations.InterventionAlgebra

noncomputable section

def Commutes (f g : S → S) : Prop := ∀ s, f (g s) = g (f s)
def Idempotent (f : S → S) : Prop := ∀ s, f (f s) = f s
theorem commute_symm (f g : S → S) (h : Commutes f g) : Commutes g f := by intro s; exact (h s).symm
theorem commuting_idempotents (f g : S → S) (hf : Idempotent f) (hg : Idempotent g) (hc : Commutes g f) : Idempotent (f ∘ g) := by
  intro s; change f (g (f (g s))) = f (g s); rw [hc (g s), hf (g (g s)), hg s]
theorem commute_observable (f g : S → S) (o : S → O) (h : Commutes f g) (s : S) : o (f (g s)) = o (g (f s)) := by rw [h s]

end

end Knowledge.Foundations.InterventionAlgebra
