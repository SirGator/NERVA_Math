import Mathlib

/-!
# Sparse winner selection and separation of score order

Sources / inspiration: MATHLIB, INFOMORPHIC, INHIBITION.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.SparseCompetition

def Winner (scores : I → ℝ) (i : I) : Prop := ∀ j, scores j ≤ scores i
def StrictWinner (scores : I → ℝ) (i : I) : Prop := ∀ j, j ≠ i → scores j < scores i
theorem strict_unique (s : I → ℝ) {i j : I} (hi : StrictWinner s i) (hj : Winner s j) : j=i := by by_contra hn; exact (not_lt_of_ge (hj i)) (hi j hn)
theorem strict_is_winner (s : I → ℝ) (i : I) (h : StrictWinner s i) : Winner s i := by intro j; by_cases he : j=i; · simp [he]; · exact le_of_lt (h j he)
theorem shift_invariant (s : I → ℝ) (c : ℝ) (i : I) : Winner (fun j => s j+c) i ↔ Winner s i := by constructor <;> intro h j <;> have h₀ := h j <;> dsimp at * <;> linarith
theorem positive_scale_invariant (s : I → ℝ) (c : ℝ) (i : I) (hc : 0<c) : Winner (fun j => c*s j) i ↔ Winner s i := by constructor <;> intro h j; · exact le_of_mul_le_mul_left (h j) hc; · exact mul_le_mul_of_nonneg_left (h j) hc.le
def EmergentWinnerAllocationTarget (s : H → I → ℝ) (a b : H) : Prop := ∃ i j, i ≠ j ∧ StrictWinner (s a) i ∧ StrictWinner (s b) j

end Knowledge.ArtificialIntelligence.SparseCompetition
