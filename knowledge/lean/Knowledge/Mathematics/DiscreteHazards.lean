import Mathlib

/-!
# Survival probabilities and changing hazards

Sources / inspiration: MATHLIB, CASCADE, BOUNDED-SYNAPSES.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Mathematics.DiscreteHazards

def survival (p : ℝ) (n : ℕ) : ℝ := (1-p)^n
def hazardValid (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1
theorem survival_zero (p : ℝ) : survival p 0 = 1 := by simp [survival]
theorem survival_succ (p : ℝ) (n : ℕ) : survival p (n+1) = survival p n * (1-p) := by simp [survival,pow_succ]
theorem survival_nonnegative (p : ℝ) (n : ℕ) (h : hazardValid p) : 0 ≤ survival p n := by unfold survival; exact pow_nonneg (by linarith [h.2]) _
theorem survival_nonincreasing (p : ℝ) (n : ℕ) (h : hazardValid p) : survival p (n+1) ≤ survival p n := by
  rw [survival_succ]; have hs := survival_nonnegative p n h; nlinarith [mul_nonneg hs h.1]
theorem no_hazard_preserves (n : ℕ) : survival 0 n = 1 := by simp [survival]
def VariableHazardTarget (p : ℕ → ℝ) (s : ℕ → ℝ) : Prop := s 0 = 1 ∧ ∀ n, s (n+1) = s n*(1-p n)

end Knowledge.Mathematics.DiscreteHazards
