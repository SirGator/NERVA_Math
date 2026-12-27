import NERVA.Dynamics.Interaction
import Token.Stability.ContextPair

/-!
# Four direct decisions under two independent interventions

The assignment and query may each have large effects on every output.
Only their interaction can support a strict reversal of both decisions.
We bound the product of the four probabilities, with no independence
assumption about the histories that produced them.
-/

namespace NERVA.Token.AssignmentSquare

open Dynamics.Interaction DirectPorts ContextPair

noncomputable section

variable {V : Type} [Fintype V] (x y u v : V → ℝ) (a b : V)

omit [Fintype V] in
theorem two_contrasts :
    mixed x y u v a b = contrast x y a b + contrast u v b a := by
  unfold mixed contrast
  ring

theorem positive [DecidableEq V] (diff : a ≠ b)
    (hx : StrictTopK Finset.univ {a} 1 x) (hy : StrictTopK Finset.univ {b} 1 y)
    (hu : StrictTopK Finset.univ {b} 1 u) (hv : StrictTopK Finset.univ {a} 1 v) :
    0 < mixed x y u v a b := by
  rw [two_contrasts]
  exact add_pos ((abs_nonneg _).trans_lt ((winners_iff x y a b diff).mp ⟨hx,hy⟩).1)
    ((abs_nonneg _).trans_lt ((winners_iff u v b a diff.symm).mp ⟨hu,hv⟩).1)

/-- The best possible joint confidence for a given interaction
requires balanced correct gaps and no competing outside mass. -/
theorem four_bound (T : ℝ) (diff : a ≠ b) :
    (probability T x a * probability T y b) *
      (probability T u b * probability T v a) ≤
      1 / (1 + Real.exp (-mixed x y u v a b / (4*T))) ^ 4 := by
  have pos : 0 ≤ probability T u b * probability T v a :=
    mul_nonneg (maskedSoftmax_nonneg _ _ _) (maskedSoftmax_nonneg _ _ _)
  have l := joint_bound x y a b T diff
  have r := joint_bound u v b a T diff.symm
  refine (mul_le_mul l r pos (by positivity)).trans ?_
  rw [one_div, one_div, ← mul_inv, ← one_div, ← mul_pow]
  apply one_div_le_one_div_of_le (by positivity)
  let p := -contrast x y a b / (4*T)
  let q := -contrast u v b a / (4*T)
  have ex : -contrast x y a b / (2*T) = p + p := by unfold p; ring
  have ey : -contrast u v b a / (2*T) = q + q := by unfold q; ring
  have both : -mixed x y u v a b / (4*T) = p + q := by
    rw [two_contrasts]; unfold p q; ring
  rw [ex, ey, both, Real.exp_add, Real.exp_add, Real.exp_add]
  have h : (1 + Real.exp p * Real.exp q) ^ 2 ≤
      (1 + Real.exp p * Real.exp p) * (1 + Real.exp q * Real.exp q) := by
    nlinarith [sq_nonneg (Real.exp p - Real.exp q)]
  calc
    _ = ((1 + Real.exp p * Real.exp q) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h 2

theorem weak_interaction {T : ℝ} (t : 0 < T) (diff : a ≠ b)
    (h : mixed x y u v a b ≤ 0) :
    (probability T x a * probability T y b) *
      (probability T u b * probability T v a) ≤ 1 / 16 := by
  refine (four_bound x y u v a b T diff).trans ?_
  apply one_div_le_one_div_of_le (by norm_num)
  have hx : 1 ≤ Real.exp (-mixed x y u v a b / (4*T)) :=
    Real.one_le_exp_iff.mpr (div_nonneg (neg_nonneg.mpr h) (by positivity))
  calc
    (16 : ℝ) = 2 ^ 4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4

end
end NERVA.Token.AssignmentSquare
