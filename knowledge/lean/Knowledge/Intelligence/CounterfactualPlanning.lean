import Mathlib

/-!
# Model errors, robust action preference and counterfactual distinction

Sources / inspiration: MATHLIB, LEGG.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Intelligence.CounterfactualPlanning

def Best (score : A → ℝ) (a : A) : Prop := ∀ b, score b ≤ score a
def ApproxModel (p q : A → ℝ) (ε : ℝ) : Prop := ∀ a, |p a-q a|≤ε
def RobustBest (score : A → ℝ) (a : A) (gap : ℝ) : Prop := ∀ b, b≠a → score b+gap ≤ score a
theorem robust_best_under_error (p q : A → ℝ) (a : A) (ε gap : ℝ) (h : ApproxModel p q ε) (hg : RobustBest p a gap) (hb : 2*ε≤gap) : Best q a := by
  intro b
  by_cases he : b=a
  · simp [he]
  · have h1 := (abs_le.mp (h a)).2
    have h2 := (abs_le.mp (h b)).1
    have h3 := hg b he
    linarith
theorem zero_error_identical (p q : A → ℝ) (h : ApproxModel p q 0) : p=q := by funext a; have h1 := abs_le.mp (h a); linarith
def CounterfactualSensitivityTarget (model : S → A → Y) (s : S) : Prop := ∃ a b, model s a≠model s b

end Knowledge.Intelligence.CounterfactualPlanning
