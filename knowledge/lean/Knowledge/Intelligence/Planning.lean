import Mathlib
import Knowledge.Foundations.Systems

/-!
# Planning and model-based action

Sources / inspiration: MATHLIB, LEGG.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Intelligence.Planning

open Knowledge.Foundations.Systems

def Plan (step : S → A → S) (s : S) (actions : List A) : S := runFrom step s actions

def Achievable (step : S → A → S) (goal : S → Prop) (s : S) : Prop := ∃ acts, goal (Plan step s acts)

def BoundedPlan (step : S → A → S) (goal : S → Prop) (s : S) (b : ℕ) : Prop := ∃ acts, acts.length ≤ b ∧ goal (Plan step s acts)

def WorldModelCorrect (model real : S → A → S) : Prop := ∀ s a, model s a = real s a

def Policy (S A : Type*) := S → A

def rollout (step : S → A → S) (policy : Policy S A) : ℕ → S → S
  | 0, s => s
  | n+1, s => rollout step policy n (step s (policy s))

theorem goal_now_achievable (f : S → A → S) (goal : S → Prop) (s : S) (h : goal s) : Achievable f goal s := ⟨[],h⟩

theorem bounded_implies_achievable (f : S → A → S) (goal : S → Prop) (s : S) (b : ℕ) (h : BoundedPlan f goal s b) : Achievable f goal s := by
  obtain ⟨acts,_,hg⟩ := h; exact ⟨acts,hg⟩

theorem plan_append (f : S → A → S) (s : S) (xs ys : List A) : Plan f s (xs++ys) = Plan f (Plan f s xs) ys := runFrom_append f s xs ys

theorem exact_model_plan (model real : S → A → S) (h : WorldModelCorrect model real) (s : S) (xs : List A) : Plan model s xs = Plan real s xs := by
  have he : model = real := by funext s a; exact h s a
  rw [he]

def ContingentPolicyTarget (step : S → A → S) (goal : S → Prop) (starts : Set S) (horizon : ℕ) : Prop :=
  ∃ p : Policy S A, ∀ s ∈ starts, goal (rollout step p horizon s)

def CostDominates (cost : List A → ℝ) (a b : List A) : Prop := cost a ≤ cost b

def OptimalPlanTarget (step : S → A → S) (goal : S → Prop) (cost : List A → ℝ) (s : S) (a : List A) : Prop :=
  goal (Plan step s a) ∧ ∀ b, goal (Plan step s b) → cost a ≤ cost b

end Knowledge.Intelligence.Planning
