import Mathlib
import Token.Memory.Associative

namespace NERVA.Token

open Matrix

/-- A linear memory of width d cannot exactly encode and recover all
independent scalar assignments to k keys unless d is at least k.
This applies to fixed-key writes whenever their final state is linear
in the assigned values, and to linear reads of that state. -/
theorem keyWidth_ge_of_exact_linear_recall {k d : ℕ}
    (write : Matrix (Fin d) (Fin k) ℝ) (read : Matrix (Fin k) (Fin d) ℝ)
    (exactRecall : ∀ values, read *ᵥ (write *ᵥ values) = values) : k ≤ d := by
  have identity : read * write = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro values
    rw [← Matrix.mulVec_mulVec, exactRecall, Matrix.one_mulVec]
  calc
    k = (read * write).rank := by simp [identity]
    _ ≤ read.rank := Matrix.rank_mul_le_left _ _
    _ ≤ d := Matrix.rank_le_width _

/-- For additive writes without decay, each projected key contributes
its scalar value times that key to the state. Reading all the keys
therefore applies the Gram matrix to the assignment. -/
theorem additive_recall_is_gram {k d : ℕ}
    (keys : Matrix (Fin k) (Fin d) ℝ) (values : Fin k → ℝ) (i : Fin k) :
    associationRead (keysᵀ *ᵥ values) (keys i) =
      ((keys * keysᵀ) *ᵥ values) i := by
  rw [← Matrix.mulVec_mulVec]
  simp only [associationRead, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Orthonormal keys suffice for exact scalar recall by additive writes
with no decay and a shared key/query projection. -/
theorem additive_recall_of_orthonormal_keys {k d : ℕ}
    (keys : Matrix (Fin k) (Fin d) ℝ) (orthonormal : keys * keysᵀ = 1)
    (values : Fin k → ℝ) (i : Fin k) :
    associationRead (keysᵀ *ᵥ values) (keys i) = values i := by
  rw [additive_recall_is_gram, orthonormal, Matrix.one_mulVec]

end NERVA.Token
