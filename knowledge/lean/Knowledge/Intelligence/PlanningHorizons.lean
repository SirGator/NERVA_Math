import Mathlib

/-!
# Finite-horizon planning and delayed consequences

Sources / inspiration: MATHLIB, LEGG.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Intelligence.PlanningHorizons

variable {S A : Type*}
def execute (f : S → A → S) : S → List A → S
 | s, [] => s
 | s, a::as => execute f (f s a) as
def CanReach (f : S → A → S) (s t : S) (n : ℕ) : Prop := ∃ plan : List A, plan.length ≤ n ∧ execute f s plan = t
theorem execute_append (f : S → A → S) (s : S) (p q : List A) : execute f s (p++q) = execute f (execute f s p) q := by induction p generalizing s with | nil => rfl | cons a p ih => simp [execute,ih]
theorem reach_self (f : S → A → S) (s : S) : CanReach f s s 0 := ⟨[],by simp, rfl⟩
theorem reach_monotone (f : S → A → S) (s t : S) (n m : ℕ) (h : n ≤ m) (hr : CanReach f s t n) : CanReach f s t m := by obtain ⟨p,hp,he⟩ := hr; exact ⟨p,hp.trans h,he⟩
theorem reach_compose (f : S → A → S) (s t u : S) (n m : ℕ) (h₁ : CanReach f s t n) (h₂ : CanReach f t u m) : CanReach f s u (n+m) := by
  obtain ⟨p,hp,he⟩ := h₁; obtain ⟨q,hq,hf⟩ := h₂
  refine ⟨p++q, ?_, ?_⟩; · simp; omega
  · rw [execute_append,he,hf]
def AutonomousPlanningTarget (f : S → A → S) (policy : S → S → List A) (n : ℕ) : Prop := ∀ s t, CanReach f s t n → execute f s (policy s t) = t

end Knowledge.Intelligence.PlanningHorizons
