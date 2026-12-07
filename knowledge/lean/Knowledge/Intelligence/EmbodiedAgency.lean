import Mathlib

/-!
# Closed-loop behavior, sensor ambiguity and action consequences

Sources / inspiration: LEGG, NERVA-FRAME.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Intelligence.EmbodiedAgency

structure Agent (S O A : Type*) where
  observe : S → O
  policy : O → A
  transition : S → A → S

def closedStep (a : Agent S O A) (s : S) : S := a.transition s (a.policy (a.observe s))
def GoalPolicy (a : Agent S O A) (goal : S → Prop) : Prop := ∀ s, goal (closedStep a s)
def ActionSensitive (a : Agent S O A) (s : S) : Prop := ∃ x y, a.transition s x ≠ a.transition s y
def RequiredAction (a : Agent S O A) (target : S → A) : Prop := ∀ s, a.policy (a.observe s) = target s

theorem same_observation_same_action (a : Agent S O A) (x y : S) (h : a.observe x = a.observe y) : a.policy (a.observe x) = a.policy (a.observe y) := congrArg a.policy h
theorem ambiguity_blocks_policy (a : Agent S O A) (t : S → A) (x y : S) (ho : a.observe x = a.observe y) (ht : t x ≠ t y) : ¬ RequiredAction a t := by intro h; apply ht; rw [← h x,← h y,ho]
theorem insensitive_action (a : Agent S O A) (s : S) (h : ¬ ActionSensitive a s) (x y : A) : a.transition s x = a.transition s y := by by_contra hn; exact h ⟨x,y,hn⟩
def ClosedLoopAdaptationTarget (a : Agent S O A) (score : S → ℝ) (δ : ℝ) : Prop := ∃ s, score s+δ ≤ score (closedStep a s)

end Knowledge.Intelligence.EmbodiedAgency
