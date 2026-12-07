import Mathlib

/-!
# Weighted causal paths, adding shortcuts and resource costs

Sources / inspiration: MATHLIB, SMALL-WORLD, EFFECTOME.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ComputerScience.PathBudgets

def pathCost (cost : I → I → ℕ) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => cost a b + pathCost cost (b :: xs)
theorem two_vertices (cost : I → I → ℕ) (a b : I) : pathCost cost [a,b] = cost a b := rfl
theorem three_vertices (cost : I → I → ℕ) (a b c : I) : pathCost cost [a,b,c] = cost a b + cost b c := by simp [pathCost]
theorem shortcut_improves (cost : I → I → ℕ) (a b c : I) (h : cost a c < cost a b + cost b c) : pathCost cost [a,c] < pathCost cost [a,b,c] := by simpa [pathCost] using h
def EdgeFeasible (enabled : I → I → Prop) : List I → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => enabled a b ∧ EdgeFeasible enabled (b :: xs)
theorem infeasible_edge_breaks_path (enabled : I → I → Prop) (a b : I) (xs : List I) (h : ¬ enabled a b) : ¬ EdgeFeasible enabled (a :: b :: xs) := by intro hp; exact h hp.1
def BudgetedRouteTarget (cost : I → I → ℕ) (enabled : I → I → Prop) (p : List I) (budget : ℕ) : Prop := EdgeFeasible enabled p ∧ pathCost cost p ≤ budget

end Knowledge.ComputerScience.PathBudgets
