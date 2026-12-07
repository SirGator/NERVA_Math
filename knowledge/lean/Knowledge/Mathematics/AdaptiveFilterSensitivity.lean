import Mathlib

/-!
# Impulse responses and filter perturbations

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Mathematics.AdaptiveFilterSensitivity

noncomputable section

def filterStep (a x u : ℝ) := a*x+u
def impulseResponse (a : ℝ) (n : ℕ) := a^n
theorem impulse_recurrence (a : ℝ) (n : ℕ) : impulseResponse a (n+1) = a*impulseResponse a n := by unfold impulseResponse; rw [pow_succ]; ring
theorem superposition_step (a x y u v : ℝ) : filterStep a (x+y) (u+v) = filterStep a x u + filterStep a y v := by unfold filterStep; ring
theorem perturbation_exact (a b x y u v : ℝ) : filterStep a x u-filterStep b y v = a*(x-y)+(a-b)*y+(u-v) := by unfold filterStep; ring
theorem impulse_abs_bound (a : ℝ) (ha : |a| ≤ 1) (n : ℕ) : |impulseResponse a n| ≤ 1 := by
  unfold impulseResponse; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha

end

end Knowledge.Mathematics.AdaptiveFilterSensitivity
