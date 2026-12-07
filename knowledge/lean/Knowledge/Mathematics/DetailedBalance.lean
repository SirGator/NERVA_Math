import Mathlib

/-!
# Two-state stochastic sampling, stationary flows and mixing

Sources / inspiration: MATHLIB, SYNAPTIC-SAMPLING.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.DetailedBalance

def advance (a b p : ℝ) : ℝ := (1-a)*p + b*(1-p)
def Balanced (a b p : ℝ) : Prop := a*p = b*(1-p)
theorem balanced_fixed (a b p : ℝ) (h : Balanced a b p) : advance a b p = p := by unfold Balanced at h; unfold advance; linarith
theorem fixed_balanced (a b p : ℝ) (h : advance a b p = p) : Balanced a b p := by unfold advance at h; unfold Balanced; linarith
theorem difference_mode (a b p q : ℝ) : advance a b p - advance a b q = (1-a-b)*(p-q) := by unfold advance; ring
theorem stationary_formula (a b : ℝ) (h : a+b ≠ 0) : Balanced a b (b/(a+b)) := by unfold Balanced; field_simp [h]; ring
theorem bounds (a b p : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1) : advance a b p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨ha0,ha1⟩ := ha; obtain ⟨hb0,hb1⟩ := hb; obtain ⟨hp0,hp1⟩ := hp
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) hp0) (mul_nonneg hb0 (by linarith))
  · unfold advance; nlinarith [mul_nonneg ha0 hp0,mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hp1)]
def MixingTarget (a b : ℝ) : Prop := |1-a-b| < 1

end Knowledge.Mathematics.DetailedBalance
