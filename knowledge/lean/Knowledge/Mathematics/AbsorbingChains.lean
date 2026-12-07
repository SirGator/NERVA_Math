import Mathlib

/-!
# Two-state absorbing chain, survival and cumulative hazard

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Mathematics.AbsorbingChains

noncomputable section

def survival (p : ℝ) (n : ℕ) := (1-p)^n
def absorbed (p : ℝ) (n : ℕ) := 1-survival p n
theorem survival_succ (p : ℝ) (n : ℕ) : survival p (n+1) = (1-p)*survival p n := by simp [survival,pow_succ,mul_comm]
theorem survival_nonneg (p : ℝ) (hp : p ≤ 1) (n : ℕ) : 0 ≤ survival p n := by exact pow_nonneg (by linarith) _
theorem absorbed_increment (p : ℝ) (n : ℕ) : absorbed p (n+1)-absorbed p n = p*survival p n := by unfold absorbed; rw [survival_succ]; ring
theorem absorbed_monotone_step (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) : absorbed p n ≤ absorbed p (n+1) := by
  have h := mul_nonneg h0 (survival_nonneg p h1 n)
  rw [← absorbed_increment] at h; linarith

end

end Knowledge.Mathematics.AbsorbingChains
