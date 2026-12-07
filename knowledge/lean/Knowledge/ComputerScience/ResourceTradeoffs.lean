import Mathlib

/-!
# Work, latency and resource bounds in a parallel schedule abstraction

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ComputerScience.ResourceTradeoffs

noncomputable section

def Feasible (work workers steps : ℕ) : Prop := work≤workers*steps
theorem one_worker (w t : ℕ) : Feasible w 1 t ↔ w≤t := by simp [Feasible]
theorem zero_workers (w t : ℕ) (h : Feasible w 0 t) : w=0 := by simp [Feasible] at h; omega
theorem sequential_bottleneck (work workers steps chain : ℕ) (h : Feasible work workers steps) (hc : chain ≤ steps) : max chain (work / workers) ≤ steps := by
  apply max_le hc
  by_cases hw : workers=0
  · simp [hw]
  · exact Nat.div_le_of_le_mul h

end

end Knowledge.ComputerScience.ResourceTradeoffs
