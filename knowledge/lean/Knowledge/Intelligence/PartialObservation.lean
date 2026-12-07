import Mathlib

/-!
# Perceptual aliasing and history-dependent decisions

Sources / inspiration: MATHLIB, CAUSALSTATE, CHOLLET.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Intelligence.PartialObservation

variable {S O A : Type*}
def ReactiveSuccess (obs : S → O) (policy : O → A) (goal : S → A) : Prop := ∀ s, policy (obs s) = goal s
def HistorySuccess (history : S → List O) (policy : List O → A) (goal : S → A) : Prop := ∀ s, policy (history s) = goal s
theorem reactive_aliasing (obs : S → O) (goal : S → A) (s t : S) (ho : obs s = obs t) (hg : goal s ≠ goal t) : ¬ ∃ policy, ReactiveSuccess obs policy goal := by rintro ⟨p,h⟩; apply hg; rw [← h s,← h t,ho]
theorem historical_aliasing (history : S → List O) (goal : S → A) (s t : S) (hh : history s = history t) (hg : goal s ≠ goal t) : ¬ ∃ policy, HistorySuccess history policy goal := by rintro ⟨p,h⟩; apply hg; rw [← h s,← h t,hh]
def GoalSufficientHistory (history : S → List O) (goal : S → A) : Prop := ∀ s t, history s = history t → goal s = goal t
theorem successful_history_sufficient (history : S → List O) (goal : S → A) (p : List O → A) (h : HistorySuccess history p goal) : GoalSufficientHistory history goal := by intro s t hh; rw [← h s,← h t,hh]
def EmergentHistoryPolicyTarget (history : S → List O) (goal : S → A) : Prop := ∃ p, HistorySuccess history p goal

end Knowledge.Intelligence.PartialObservation
