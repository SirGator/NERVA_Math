import Mathlib

/-!
# Planning under hard resources with prefix-monotone costs

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Intelligence.FeasiblePlans

noncomputable section

def total (cost : A → ℕ) (plan : List A) : ℕ := (plan.map cost).sum
def Feasible (cost : A → ℕ) (budget : ℕ) (plan : List A) : Prop := total cost plan≤budget
theorem append_cost (c : A → ℕ) (p q : List A) : total c (p++q)=total c p+total c q := by simp [total,List.map_append,List.sum_append]
theorem prefix_feasible (c : A → ℕ) (b : ℕ) (p q : List A) (h : Feasible c b (p++q)) : Feasible c b p := by unfold Feasible at *; rw [append_cost] at h; omega
theorem append_with_budget (c : A → ℕ) (b d : ℕ) (p q : List A) (h : Feasible c b p) (k : Feasible c d q) : Feasible c (b+d) (p++q) := by unfold Feasible at *; rw [append_cost]; omega

end

end Knowledge.Intelligence.FeasiblePlans
