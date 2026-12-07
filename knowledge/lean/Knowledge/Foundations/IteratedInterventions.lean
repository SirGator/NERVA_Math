import Mathlib

/-!
# Repeated intervention and observational invariants

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Foundations.IteratedInterventions

noncomputable section

def repeatStep (f : S → S) (s : S) : ℕ → S
 | 0 => s
 | n+1 => f (repeatStep f s n)
theorem repeat_preserves (f : S → S) (P : S → Prop) (s : S) (h0 : P s) (h : ∀ x, P x → P (f x)) : ∀ n, P (repeatStep f s n) := by
  intro n; induction n with
  | zero => exact h0
  | succ n ih => exact h _ ih
theorem idempotent_repeat (f : S → S) (h : ∀ x, f (f x) = f x) (s : S) (n : ℕ) : repeatStep f s (n+1) = f s := by
  induction n with
  | zero => rfl
  | succ n ih => change f (repeatStep f s (n+1)) = f s; rw [ih,h]
theorem observation_unchanged (f : S → S) (o : S → A) (h : ∀ s, o (f s) = o s) (s : S) : ∀ n, o (repeatStep f s n) = o s := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => change o (f (repeatStep f s n)) = o s; rw [h,ih]

end

end Knowledge.Foundations.IteratedInterventions
