import Mathlib

/-!
# Finite dissipation and cumulative expenditure

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Mathematics.FiniteEnergyBudget

noncomputable section

open scoped BigOperators
def Dissipative (E : ℕ → ℝ) (cost : ℕ → ℝ) : Prop := ∀ n, E (n+1)+cost n ≤ E n
theorem cumulative_cost (E c : ℕ → ℝ) (h : Dissipative E c) (n : ℕ) : E n + ∑ i ∈ Finset.range n, c i ≤ E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [h n]
theorem finite_budget (E c : ℕ → ℝ) (h : Dissipative E c) (hn : ∀ n, 0 ≤ E n) (n : ℕ) : (∑ i ∈ Finset.range n, c i) ≤ E 0 := by
  linarith [cumulative_cost E c h n,hn n]
theorem constant_cost_limit (E : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h : Dissipative E (fun _ => c)) (hn : ∀ n, 0 ≤ E n) (n : ℕ) : (n : ℝ) ≤ E 0 / c := by
  apply (le_div_iff₀ hc).2
  simpa using finite_budget E (fun _ => c) h hn n

end

end Knowledge.Mathematics.FiniteEnergyBudget
