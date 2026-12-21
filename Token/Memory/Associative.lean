import Mathlib

namespace NERVA.Token

open scoped BigOperators

/-- A scalar output coordinate of an associative read. -/
def associationRead {n : ℕ} (row query : Fin n → ℝ) : ℝ :=
  ∑ i, row i * query i

/-- One write updates each coefficient of the selected output coordinate. -/
def associationWrite {n : ℕ} (r value : ℝ) (row key : Fin n → ℝ) : Fin n → ℝ :=
  fun i => r * row i + value * key i

/-- A new association contributes in proportion to key-query overlap. -/
theorem associationRead_write {n : ℕ} (r value : ℝ) (row key query : Fin n → ℝ) :
    associationRead (associationWrite r value row key) query =
      r * associationRead row query + value * associationRead key query := by
  simp only [associationRead, associationWrite, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Orthogonal writes introduce zero interference for this query. -/
theorem associationRead_write_orthogonal {n : ℕ} (r value : ℝ)
    (row key query : Fin n → ℝ) (h : associationRead key query = 0) :
    associationRead (associationWrite r value row key) query = r * associationRead row query := by
  rw [associationRead_write, h, mul_zero, add_zero]

end NERVA.Token
