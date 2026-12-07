import Mathlib

/-!
# Binary Bayesian evidence and posterior odds

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Mathematics.BayesianUpdates

def evidence (p a b : ℝ) : ℝ := p*a + (1-p)*b
noncomputable def posterior (p a b : ℝ) : ℝ := p*a / evidence p a b
theorem evidence_nonneg (p a b : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ evidence p a b := by unfold evidence; positivity
theorem evidence_pos (p a b : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) : 0 < evidence p a b := by unfold evidence; positivity
theorem posterior_nonneg (p a b : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) (he : 0 < evidence p a b) : 0 ≤ posterior p a b := div_nonneg (mul_nonneg hp ha) he.le
theorem posterior_le_one (p a b : ℝ) (hp : p ≤ 1) (hb : 0 ≤ b) (he : 0 < evidence p a b) : posterior p a b ≤ 1 := by
  unfold posterior; apply (div_le_iff₀ he).2; unfold evidence; nlinarith [mul_nonneg (sub_nonneg.mpr hp) hb]
theorem uninformative_evidence (p a : ℝ) (ha : a ≠ 0) : posterior p a a = p := by
  unfold posterior evidence; have h : p*a+(1-p)*a=a := by ring
  rw [h]; field_simp
theorem posterior_increases (p a b : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hab : b ≤ a) (he : 0 < evidence p a b) : p ≤ posterior p a b := by
  unfold posterior; apply (le_div_iff₀ he).2; unfold evidence
  nlinarith [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (sub_nonneg.mpr hab)]
def LocalBayesianApproximationTarget (rule : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) : Prop := ∀ p a b, 0 ≤ p → p ≤ 1 → 0 ≤ a → 0 ≤ b → 0 < evidence p a b → |rule p a b - posterior p a b| ≤ ε

end Knowledge.Mathematics.BayesianUpdates
