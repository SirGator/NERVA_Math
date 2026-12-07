import Mathlib

/-!
# Refractory timing and firing-rate limitations

Sources / inspiration: MATHLIB, NERVA-CORE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.RefractoryDynamics

def Allowed (last now refractory : ℕ) : Prop := last+refractory ≤ now
def RefractoryTrain (spike : ℕ → ℕ) (r : ℕ) : Prop := ∀ i, Allowed (spike i) (spike (i+1)) r
theorem minimum_elapsed (spike : ℕ → ℕ) (r : ℕ) (h : RefractoryTrain spike r) (n : ℕ) : spike 0+n*r ≤ spike n := by
  induction n with
  | zero => simp
  | succ n ih => have hn := h n; unfold Allowed at hn; rw [Nat.succ_mul]; omega
theorem count_budget (spike : ℕ → ℕ) (r n T : ℕ) (h : RefractoryTrain spike r) (ht : spike n ≤ T) : n*r ≤ T := by have hb := minimum_elapsed spike r h n; omega
theorem positive_refractory_strict (spike : ℕ → ℕ) (r : ℕ) (h : RefractoryTrain spike r) (hr : 0 < r) (i : ℕ) : spike i < spike (i+1) := by have hi := h i; unfold Allowed at hi; omega
def EventTimingTarget (spike : ℕ → ℕ) (r T n : ℕ) : Prop := RefractoryTrain spike r ∧ spike n ≤ T

end Knowledge.Neurobiology.RefractoryDynamics
