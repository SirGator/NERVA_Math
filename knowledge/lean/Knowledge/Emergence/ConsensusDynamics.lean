import Mathlib

/-!
# Pairwise consensus and invariant mean

Sources / inspiration: MATHLIB, CAUSALMACRO.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Emergence.ConsensusDynamics

def step (a : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := ((1-a)*s.1+a*s.2,a*s.1+(1-a)*s.2)
theorem sum_preserved (a : ℝ) (s : ℝ × ℝ) : (step a s).1+(step a s).2 = s.1+s.2 := by unfold step; ring
theorem difference_multiplier (a : ℝ) (s : ℝ × ℝ) : (step a s).1-(step a s).2 = (1-2*a)*(s.1-s.2) := by unfold step; ring
theorem exact_consensus (s : ℝ × ℝ) : (step (1/2) s).1 = (step (1/2) s).2 := by unfold step; ring
theorem consensus_fixed (a x : ℝ) : step a (x,x) = (x,x) := by apply Prod.ext <;> simp [step] <;> ring
theorem consensus_contracts (a : ℝ) (s : ℝ × ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : |(step a s).1-(step a s).2| ≤ |s.1-s.2| := by
  rw [difference_multiplier,abs_mul]; have h : |1-2*a| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (abs_nonneg (s.1-s.2))]
def DistributedConsensusTarget (step : S → S) (value : S → I → ℝ) (ε : ℝ) : Prop := ∃ n : ℕ, ∀ s i j, |value ((step^[n]) s) i-value ((step^[n]) s) j| ≤ ε

end Knowledge.Emergence.ConsensusDynamics
