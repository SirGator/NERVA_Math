import Mathlib

/-!
# Action-dependent observation can resolve passive ambiguity

Sources / inspiration: MATHLIB, CHOLLET, LEGG.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Intelligence.CounterfactualDistinguishability

variable {S A O : Type*}
def PassiveAlias (observe : S → O) (s t : S) : Prop := observe s=observe t
def DistinguishingAction (effect : S → A → O) (s t : S) : Prop := ∃ a, effect s a≠effect t a
theorem no_action_distinguishes (effect : S → A → O) (s t : S) (h : ∀ a, effect s a=effect t a) : ¬ DistinguishingAction effect s t := by rintro ⟨a,ha⟩; exact ha (h a)
theorem passive_policy_cannot_disambiguate (observe : S → O) (policy : O → A) {s t : S} (h : PassiveAlias observe s t) : policy (observe s)=policy (observe t) := by rw [h]
theorem active_observation_separates (effect : S → A → O) (s t : S) (h : DistinguishingAction effect s t) : ∃ a, s≠t ∧ effect s a≠effect t a := by obtain ⟨a,ha⟩ := h; exact ⟨a,by intro he; apply ha; rw [he],ha⟩
def AutonomousDisambiguationTarget (observe : S → O) (effect : S → A → O) (policy : O → A) : Prop := ∀ s t, PassiveAlias observe s t → DistinguishingAction effect s t → effect s (policy (observe s))≠effect t (policy (observe s))

end Knowledge.Intelligence.CounterfactualDistinguishability
