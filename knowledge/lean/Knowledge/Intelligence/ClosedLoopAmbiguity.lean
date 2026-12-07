import Mathlib

/-!
# Observational aliasing and conflicting required actions

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Intelligence.ClosedLoopAmbiguity

noncomputable section

def PolicyCorrect (observe : S → O) (policy : O → A) (good : S → A → Prop) : Prop := ∀ s, good s (policy (observe s))
theorem conflicting_actions (o : S → O) (g : S → A → Prop) (s t : S) (h : o s=o t) (disjoint : ∀ a, g s a → ¬ g t a) : ¬ ∃ p, PolicyCorrect o p g := by
  rintro ⟨p,hp⟩; have ht := hp t; rw [← h] at ht; exact disjoint _ (hp s) ht
def HistoryPolicyTarget (o : List O → A) (good : List O → A → Prop) : Prop := ∀ h, good h (o h)

end

end Knowledge.Intelligence.ClosedLoopAmbiguity
