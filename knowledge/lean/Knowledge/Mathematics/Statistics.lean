import Mathlib

/-!
# Paired effects, factorial interactions and bounded observations

Sources / inspiration: MATHLIB, NERVA-DEFERRED.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.Statistics

open scoped BigOperators

def total [Fintype I] (x : I → ℝ) : ℝ := ∑ i, x i
def pairedEffect [Fintype I] (a b : I → ℝ) : ℝ := ∑ i, (b i-a i)
def interaction (a00 a01 a10 a11 : ℝ) : ℝ := a11-a10-a01+a00
def AdditiveFactorial (a00 a01 a10 a11 : ℝ) : Prop := ∃ base x y, a00=base ∧ a01=base+y ∧ a10=base+x ∧ a11=base+x+y
def SampleBounded (x : I → ℝ) (lo hi : ℝ) : Prop := ∀ i, lo ≤ x i ∧ x i ≤ hi

theorem paired_self [Fintype I] (a : I → ℝ) : pairedEffect a a = 0 := by simp [pairedEffect]
theorem paired_difference [Fintype I] (a b : I → ℝ) : pairedEffect a b = total b - total a := by simp [pairedEffect, total, Finset.sum_sub_distrib]
theorem paired_nonneg [Fintype I] (a b : I → ℝ) (h : ∀ i, a i ≤ b i) : 0 ≤ pairedEffect a b := by exact Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (h i))
theorem additive_zero_interaction (a b c d : ℝ) (h : AdditiveFactorial a b c d) : interaction a b c d = 0 := by obtain ⟨base,x,y,ha,hb,hc,hd⟩ := h; rw [ha,hb,hc,hd]; unfold interaction; ring
theorem interaction_swap (a b c d : ℝ) : interaction a b c d = interaction a c b d := by unfold interaction; ring
def IndependentSeedsHypothesis (joint product : I → ℝ) : Prop := ∀ i, joint i = product i
def ReplicationTarget (train test : ℝ) (δ : ℝ) : Prop := |train-test| ≤ δ

end Knowledge.Mathematics.Statistics
