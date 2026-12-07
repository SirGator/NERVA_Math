import Mathlib

/-!
# Branching approximation and collective activity regimes

Sources / inspiration: AVALANCHES, MATHLIB.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Emergence.CollectiveDynamics

def branchingMean (σ initial : ℝ) (n : ℕ) : ℝ := σ^n*initial
def Subcritical (σ : ℝ) : Prop := 0 ≤ σ ∧ σ < 1
def Critical (σ : ℝ) : Prop := σ = 1
def Supercritical (σ : ℝ) : Prop := 1 < σ

theorem branching_step (σ x : ℝ) (n : ℕ) : branchingMean σ x (n+1) = σ*branchingMean σ x n := by unfold branchingMean; rw [pow_succ]; ring
theorem critical_constant (x : ℝ) (n : ℕ) : branchingMean 1 x n = x := by simp [branchingMean]
theorem branching_nonnegative (σ x : ℝ) (hσ : 0 ≤ σ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ branchingMean σ x n := mul_nonneg (pow_nonneg hσ _) hx
theorem subcritical_nonincrease (σ x : ℝ) (h : Subcritical σ) (hx : 0 ≤ x) (n : ℕ) : branchingMean σ x (n+1) ≤ branchingMean σ x n := by rw [branching_step]; exact mul_le_of_le_one_left (branching_nonnegative σ x h.1 hx n) (le_of_lt h.2)
theorem supercritical_increase (σ x : ℝ) (h : Supercritical σ) (hx : 0 < x) (n : ℕ) : branchingMean σ x n < branchingMean σ x (n+1) := by
  rw [branching_step]
  have hp : 0 < branchingMean σ x n := mul_pos (pow_pos (by linarith [h]) _) hx
  nlinarith [mul_pos (sub_pos.mpr h) hp]
def CriticalityBenefitHypothesis (near far : ℝ) : Prop := far < near

end Knowledge.Emergence.CollectiveDynamics
