import Mathlib

/-!
# Local rule versus externally prescribed update

Sources / inspiration: MATHLIB, NERVA-COUPLING.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.ArtificialIntelligence.ImplicitObjective

noncomputable section

def mismatch (actual target : ℝ) := (actual-target)^2
theorem equal_target_zero (x : ℝ) : mismatch x x=0 := by simp [mismatch]
theorem opposite_targets_total_error (u a : ℝ) : mismatch u a+mismatch u (-a)=2*u^2+2*a^2 := by unfold mismatch; ring
theorem opposite_targets_lower_bound (u a : ℝ) : 2*a^2 ≤ mismatch u a+mismatch u (-a) := by rw [opposite_targets_total_error]; nlinarith [sq_nonneg u]
theorem midpoint_optimal (a b u : ℝ) : mismatch ((a+b)/2) a+mismatch ((a+b)/2) b ≤ mismatch u a+mismatch u b := by
  unfold mismatch; nlinarith [sq_nonneg (u-(a+b)/2)]

end

end Knowledge.ArtificialIntelligence.ImplicitObjective
