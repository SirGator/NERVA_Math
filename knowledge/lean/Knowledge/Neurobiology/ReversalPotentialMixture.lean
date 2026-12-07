import Mathlib

/-!
# Two conductance equilibrium as a convex mixture

Sources / inspiration: MATHLIB, COMPENSATION.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.ReversalPotentialMixture

noncomputable section

def equilibrium (g h a b : ℝ) := (g*a+h*b)/(g+h)
theorem equal_reversals (g h a : ℝ) (hs : g+h ≠ 0) : equilibrium g h a a=a := by unfold equilibrium; field_simp [hs] <;> ring
theorem between_reversals (g h a b : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h) (hs : 0 < g+h) (hab : a ≤ b) : a ≤ equilibrium g h a b ∧ equilibrium g h a b ≤ b := by
  unfold equilibrium; constructor
  · apply (le_div_iff₀ hs).2; nlinarith [mul_nonneg hh (sub_nonneg.mpr hab)]
  · apply (div_le_iff₀ hs).2; nlinarith [mul_nonneg hg (sub_nonneg.mpr hab)]
theorem swap_conductances (g h a b : ℝ) : equilibrium g h a b=equilibrium h g b a := by unfold equilibrium; rw [add_comm g h,add_comm (g*a) (h*b)]

end

end Knowledge.Neurobiology.ReversalPotentialMixture
