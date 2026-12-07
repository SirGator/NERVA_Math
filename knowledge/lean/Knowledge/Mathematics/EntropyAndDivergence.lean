import Mathlib

/-!
# Entropy and information identities with explicit domains

Sources / inspiration: MATHLIB, SHANNON, BOTTLENECK.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth. The logarithm is total in Lean; support conditions are required to model classical KL divergence. Data processing is not asserted without a Markov factorization.
-/

namespace Knowledge.Mathematics.EntropyAndDivergence

open Finset
noncomputable def entropyTerm (p : ℝ) : ℝ := -p * Real.log p
noncomputable def entropy [Fintype S] (p : S → ℝ) : ℝ := ∑ s, entropyTerm (p s)
noncomputable def klTerm (p q : ℝ) : ℝ := p * Real.log (p/q)
noncomputable def divergence [Fintype S] (p q : S → ℝ) : ℝ := ∑ s, klTerm (p s) (q s)
def SupportedOn (p q : S → ℝ) : Prop := ∀ s, p s > 0 → q s > 0
noncomputable def mutualFromEntropies (hx hy hxy : ℝ) : ℝ := hx + hy - hxy
noncomputable def conditionalFromEntropies (hxy hy : ℝ) : ℝ := hxy - hy
theorem entropy_zero : entropyTerm 0 = 0 := by simp [entropyTerm]
theorem entropy_one : entropyTerm 1 = 0 := by simp [entropyTerm]
theorem entropy_term_nonneg (p : ℝ) (h0 : 0 < p) (h1 : p ≤ 1) : 0 ≤ entropyTerm p := by unfold entropyTerm; have h := Real.log_nonpos h0.le h1; nlinarith [mul_nonneg h0.le (neg_nonneg.mpr h)]
theorem divergence_self [Fintype S] (p : S → ℝ) (hp : ∀ s, p s ≠ 0) : divergence p p = 0 := by unfold divergence klTerm; simp [hp]
theorem chain_identity (hx hy hxy : ℝ) : mutualFromEntropies hx hy hxy = hx - conditionalFromEntropies hxy hy := by unfold mutualFromEntropies conditionalFromEntropies; ring
def DataProcessingTarget (ixy ixz : ℝ) : Prop := ixz ≤ ixy

end Knowledge.Mathematics.EntropyAndDivergence
