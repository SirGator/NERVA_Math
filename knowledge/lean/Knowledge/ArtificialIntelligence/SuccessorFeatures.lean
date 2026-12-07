import Mathlib

/-!
# Finite successor features, linear reward transfer and error

Sources / inspiration: MATHLIB, SUCCESSOR.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.SuccessorFeatures

open scoped BigOperators
variable {I : Type*} [Fintype I]
def value (ψ reward : I → ℝ) : ℝ := ∑ i, ψ i * reward i
theorem reward_linearity (ψ r s : I → ℝ) (a b : ℝ) : value ψ (fun i => a*r i+b*s i) = a*value ψ r+b*value ψ s := by unfold value; rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i hi; ring
theorem occupancy_linearity (ψ χ r : I → ℝ) : value (fun i => ψ i+χ i) r = value ψ r+value χ r := by unfold value; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i hi; ring
theorem identical_successors_transfer (ψ χ : I → ℝ) (h : ψ=χ) (r : I → ℝ) : value ψ r=value χ r := by rw [h]
theorem zero_reward (ψ : I → ℝ) : value ψ (fun _ => 0)=0 := by simp [value]
def RewardIndependentAcquisitionTarget (learn : List I → I → ℝ) (actual : List I → I → ℝ) : Prop := ∀ xs i, learn xs i=actual xs i

end Knowledge.ArtificialIntelligence.SuccessorFeatures
