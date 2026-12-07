import Mathlib

/-!
# Cubic normal form, fixed points and local direction of drift

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.ScalarBifurcation

noncomputable section

def drift (μ x : ℝ) : ℝ := μ*x-x^3
def step (η μ x : ℝ) : ℝ := x+η*drift μ x
theorem odd_drift (μ x : ℝ) : drift μ (-x) = -drift μ x := by unfold drift; ring
theorem fixed_iff (η μ x : ℝ) (hη : η ≠ 0) : step η μ x=x ↔ x=0 ∨ x^2=μ := by
  have he : drift μ x=x*(μ-x^2) := by unfold drift; ring
  unfold step; rw [he]; constructor
  · intro h; have hz : η*(x*(μ-x^2))=0 := by linarith
    rcases mul_eq_zero.mp hz with h0|h0
    · exact (hη h0).elim
    · rcases mul_eq_zero.mp h0 with hx|hx
      · exact Or.inl hx
      · exact Or.inr (by linarith)
  · rintro (rfl|h) <;> simp [h]
theorem restoring_drift (μ x : ℝ) (hμ : μ ≤ 0) (hx : x ≠ 0) : x*drift μ x < 0 := by
  have hp : 0 < x^2 := sq_pos_of_ne_zero hx
  calc
    x*drift μ x = x^2*(μ-x^2) := by unfold drift; ring
    _ < 0 := mul_neg_of_pos_of_neg hp (by linarith)
theorem positive_branch_growth (μ x : ℝ) (hx : 0<x) (h : x^2<μ) : 0<drift μ x := by
  calc
    0 < x*(μ-x^2) := mul_pos hx (sub_pos.mpr h)
    _ = drift μ x := by unfold drift; ring

end

end Knowledge.Mathematics.ScalarBifurcation
