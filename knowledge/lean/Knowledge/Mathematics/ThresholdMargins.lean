import Mathlib

/-!
# Perturbation tolerance of binary decision boundaries

Sources / inspiration: MATHLIB, NERVA-CORE.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.ThresholdMargins

def decision (θ x : ℝ) : Prop := θ ≤ x
theorem positive_margin_stable (θ x e δ : ℝ) (hx : θ+δ ≤ x) (he : |e| ≤ δ) : decision θ (x+e) := by unfold decision; have h := (abs_le.mp he).1; linarith
theorem negative_margin_stable (θ x e δ : ℝ) (hx : x+δ < θ) (he : |e| ≤ δ) : ¬ decision θ (x+e) := by unfold decision; have h := (abs_le.mp he).2; linarith
theorem threshold_shift_equiv (θ x c : ℝ) : decision (θ+c) (x+c) ↔ decision θ x := by unfold decision; constructor <;> intro h <;> linarith
theorem no_margin_flip (θ ε : ℝ) (h : 0 < ε) : decision θ θ ∧ ¬ decision θ (θ-ε) := by unfold decision; exact ⟨le_rfl,by linarith⟩
def UniformDecisionMarginTarget (θ δ : ℝ) (x : ℕ → ℝ) : Prop := ∀ n, δ ≤ |x n-θ|

end Knowledge.Mathematics.ThresholdMargins
