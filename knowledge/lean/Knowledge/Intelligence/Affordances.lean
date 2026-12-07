import Mathlib

/-!
# Action feasibility, goals and embodiment

Sources / inspiration: MATHLIB, LEGG.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Intelligence.Affordances

def Feasible (enabled : S → A → Prop) (s : S) (a : A) : Prop := enabled s a
def CanReach (step : S → A → S) (enabled : S → A → Prop) (s : S) (goal : S → Prop) : Prop := ∃ a, enabled s a ∧ goal (step s a)
theorem reachable_witness (step : S → A → S) (enabled : S → A → Prop) (s : S) (goal : S → Prop) (a : A) (he : enabled s a) (hg : goal (step s a)) : CanReach step enabled s goal := ⟨a,he,hg⟩
theorem no_enabled_no_reach (step : S → A → S) (enabled : S → A → Prop) (s : S) (goal : S → Prop) (h : ∀ a, ¬ enabled s a) : ¬ CanReach step enabled s goal := by rintro ⟨a,he,hg⟩; exact h a he
theorem enlarge_actions_preserves_reach (step : S → A → S) (e f : S → A → Prop) (s : S) (goal : S → Prop) (h : ∀ s a, e s a → f s a) (hr : CanReach step e s goal) : CanReach step f s goal := by obtain ⟨a,he,hg⟩ := hr; exact ⟨a,h s a he,hg⟩
def LearnedAffordanceTarget (predict actual : S → A → Prop) : Prop := ∀ s a, predict s a ↔ actual s a

end Knowledge.Intelligence.Affordances
