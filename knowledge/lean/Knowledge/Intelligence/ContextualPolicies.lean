import Mathlib

/-!
# Policy conflicts under indistinguishable contexts

Sources / inspiration: MATHLIB, CHOLLET.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Intelligence.ContextualPolicies

noncomputable section

def Implements (obs : S → O) (desired : S → A) : Prop := ∃ policy : O → A, ∀ s, policy (obs s)=desired s
theorem conflicting_contexts (obs : S → O) (desired : S → A) (s t : S) (ho : obs s=obs t) (hd : desired s≠desired t) : ¬ Implements obs desired := by
  rintro ⟨p,hp⟩; apply hd; rw [← hp s,← hp t,ho]
theorem more_context_preserves_policy (obs : S → O) (ctx : S → C) (desired : S → A) (h : Implements obs desired) : Implements (fun s => (obs s,ctx s)) desired := by
  obtain ⟨p,hp⟩ := h; exact ⟨fun z => p z.1,hp⟩
def AdaptiveContextTarget (obs : S → O) (desired : S → A) (ctx : S → C) : Prop := ¬ Implements obs desired ∧ Implements (fun s => (obs s,ctx s)) desired

end

end Knowledge.Intelligence.ContextualPolicies
