import Mathlib

/-!
# Scalar Oja-rule dynamics and equilibria

Sources / inspiration: MATHLIB, OJA.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.OjaScalar

noncomputable section

def output (w x : ℝ) : ℝ := w*x
def delta (η w x : ℝ) : ℝ := η*output w x*(x-output w x*w)
theorem factored_delta (η w x : ℝ) : delta η w x=η*x^2*w*(1-w^2) := by unfold delta output; ring
theorem zero_fixed (η x : ℝ) : delta η 0 x=0 := by rw [factored_delta]; ring
theorem unit_fixed (η x : ℝ) : delta η 1 x=0 := by rw [factored_delta]; ring
theorem inner_positive (η w x : ℝ) (hη : 0<η) (hw : 0<w) (hw' : w<1) (hx : x≠0) : 0<delta η w x := by
  rw [factored_delta]; exact mul_pos (mul_pos (mul_pos hη (sq_pos_of_ne_zero hx)) hw) (by nlinarith)
theorem outer_negative (η w x : ℝ) (hη : 0<η) (hw : 1<w) (hx : x≠0) : delta η w x<0 := by
  rw [factored_delta]; exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hη (sq_pos_of_ne_zero hx)) (by linarith)) (by nlinarith)
def VectorConvergenceProblem (f : S → S) (principal : S → Prop) : Prop := ∀ s, ∃ n, principal ((f^[n]) s)

end

end Knowledge.ArtificialIntelligence.OjaScalar
