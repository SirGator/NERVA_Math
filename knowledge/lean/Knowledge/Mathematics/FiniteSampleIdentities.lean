import Mathlib

/-!
# Empirical mean merging and variance decomposition

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Mathematics.FiniteSampleIdentities

noncomputable section

def mergeMean (n m a b : ℝ) := (n*a+m*b)/(n+m)
def pairVariance (a b : ℝ) := ((a-(a+b)/2)^2+(b-(a+b)/2)^2)/2
theorem pair_variance_gap (a b : ℝ) : pairVariance a b = (a-b)^2/4 := by unfold pairVariance; ring
theorem merge_mean_shift (n m a b : ℝ) (h : n+m ≠ 0) : mergeMean n m a b-a = m*(b-a)/(n+m) := by unfold mergeMean; field_simp [h] <;> ring
theorem merge_symmetric (n m a b : ℝ) : mergeMean n m a b = mergeMean m n b a := by unfold mergeMean; rw [add_comm (n*a),add_comm n m]
theorem merged_mean_between (n m a b : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) (hs : 0 < n+m) (hab : a ≤ b) : a ≤ mergeMean n m a b ∧ mergeMean n m a b ≤ b := by
  unfold mergeMean; constructor
  · apply (le_div_iff₀ hs).2; nlinarith [mul_nonneg hm (sub_nonneg.mpr hab)]
  · apply (div_le_iff₀ hs).2; nlinarith [mul_nonneg hn (sub_nonneg.mpr hab)]

end

end Knowledge.Mathematics.FiniteSampleIdentities
