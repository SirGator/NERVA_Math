import Mathlib

/-!
# Branch saturation and loss of input identity

Sources / inspiration: MATHLIB, DENDRITES.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.DendriticSaturationBranches

noncomputable section

def branch (cap x : ℝ) := min cap (max 0 x)
def soma (cap x y : ℝ) := branch cap x+branch cap y
theorem saturated_branch (cap x : ℝ) (hc : 0≤cap) (hx : cap≤x) : branch cap x=cap := by unfold branch; rw [min_eq_left (le_trans hx (le_max_right 0 x))]
theorem branch_bounded (cap x : ℝ) (hc : 0≤cap) : 0≤branch cap x ∧ branch cap x≤cap := by unfold branch; exact ⟨le_min hc (le_max_left _ _),min_le_left _ _⟩
theorem two_branch_sum_not_total_saturation : soma 1 2 0 ≠ soma 1 1 1 := by norm_num [soma,branch]

end

end Knowledge.Neurobiology.DendriticSaturationBranches
