import Mathlib

namespace NERVA.Token

open scoped BigOperators

/-- An interval bounds absolute coefficients by the larger endpoint magnitude. -/
theorem abs_le_interval_endpoints (lo hi x : ℝ) (hl : lo ≤ x) (hh : x ≤ hi) :
    |x| ≤ max |lo| |hi| := by
  apply abs_le.mpr
  constructor
  · have h₁ := le_abs_self (-lo)
    rw [abs_neg] at h₁
    linarith [le_max_left |lo| |hi|]
  · exact hh.trans ((le_abs_self hi).trans (le_max_right |lo| |hi|))

/-- If every interval row sum is at most q, a matrix in the envelope
maps the sup-norm state ball of radius b into the ball of radius q*b. -/
theorem interval_matrix_step_bound {n : ℕ}
    (lo hi matrix : Fin n → Fin n → ℝ) (state : Fin n → ℝ) (q b : ℝ)
    (hb : 0 ≤ b)
    (envelope : ∀ i j, lo i j ≤ matrix i j ∧ matrix i j ≤ hi i j)
    (rowBound : ∀ i, ∑ j, max |lo i j| |hi i j| ≤ q)
    (stateBound : ∀ j, |state j| ≤ b) (i : Fin n) :
    |∑ j, matrix i j * state j| ≤ q * b := by
  calc
    |∑ j, matrix i j * state j| ≤ ∑ j, |matrix i j * state j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, max |lo i j| |hi i j| * b := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul
        (abs_le_interval_endpoints _ _ _ (envelope i j).1 (envelope i j).2)
        (stateBound j) (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
    _ = (∑ j, max |lo i j| |hi i j|) * b := (Finset.sum_mul ..).symm
    _ ≤ q * b := mul_le_mul_of_nonneg_right (rowBound i) hb

/-- The same envelope certifies geometric bounds even if the matrix
changes between steps. -/
theorem interval_matrix_iterate_bound {n : ℕ}
    (lo hi : Fin n → Fin n → ℝ) (matrix : ℕ → Fin n → Fin n → ℝ)
    (state : ℕ → Fin n → ℝ) (q b : ℝ)
    (hq : 0 ≤ q) (hb : 0 ≤ b)
    (envelope : ∀ t i j, lo i j ≤ matrix t i j ∧ matrix t i j ≤ hi i j)
    (rowBound : ∀ i, ∑ j, max |lo i j| |hi i j| ≤ q)
    (initial : ∀ j, |state 0 j| ≤ b)
    (step : ∀ t i, state (t + 1) i = ∑ j, matrix t i j * state t j)
    (t : ℕ) (i : Fin n) : |state t i| ≤ q ^ t * b := by
  induction t generalizing i with
  | zero => simpa using initial i
  | succ t ih =>
    rw [step]
    calc
      _ ≤ q * (q ^ t * b) :=
        interval_matrix_step_bound lo hi (matrix t) (state t) q _
          (mul_nonneg (pow_nonneg hq _) hb) (envelope t) rowBound ih i
      _ = q ^ (t + 1) * b := by rw [pow_succ]; ring

end NERVA.Token
