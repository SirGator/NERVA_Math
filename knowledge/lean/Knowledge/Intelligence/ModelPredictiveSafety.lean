import Mathlib

/-!
# Finite-horizon error accumulation for open-loop forecasts

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Intelligence.ModelPredictiveSafety

noncomputable section

def errorBudget (δ : ℝ) (n : ℕ) := (n : ℝ)*δ
theorem horizon_error (e : ℕ → ℝ) (δ : ℝ) (h0 : e 0≤0) (h : ∀ n, e (n+1)≤e n+δ) : ∀ n, e n≤errorBudget δ n := by
  intro n; induction n with
  | zero => simpa [errorBudget] using h0
  | succ n ih => unfold errorBudget at ih ⊢; push_cast; linarith [h n]
theorem robust_horizon_margin (e margin δ : ℝ) (n : ℕ) (h : |e|≤errorBudget δ n) (hm : errorBudget δ n<margin) : e<margin := (le_abs_self e).trans_lt (h.trans_lt hm)

end

end Knowledge.Intelligence.ModelPredictiveSafety
