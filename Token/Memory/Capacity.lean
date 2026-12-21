import Mathlib
import Token.Memory.Delta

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

private noncomputable def deltaWriteLinear {k d : ℕ}
    (r : ℝ) (key : Fin d → ℝ) (index : Fin k)
    (previous : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun values := associationDeltaWrite r (values index) (previous values) key
  map_add' x y := by
    funext j
    simp only [map_add, Pi.add_apply, associationDeltaWrite, associationWrite, associationRead,
      add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext j
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      associationDeltaWrite, associationWrite, associationRead, mul_assoc, ← Finset.mul_sum]
    ring

private noncomputable def deltaEncoding {k d : ℕ} (r : ℝ)
    (keys : Matrix (Fin k) (Fin d) ℝ) (schedule : List (Fin k)) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  schedule.foldl (fun previous index => deltaWriteLinear r (keys index) index previous) 0

/-- Apply normalized delta writes in the specified order from a zero state.
The key rows, retention and write order are fixed across assignments. -/
noncomputable def deltaRecallState {k d : ℕ} (r : ℝ)
    (keys : Matrix (Fin k) (Fin d) ℝ) (schedule : List (Fin k))
    (values : Fin k → ℝ) : Fin d → ℝ :=
  schedule.foldl (fun row i => associationDeltaWrite r (values i) row (keys i)) 0

private theorem deltaEncoding_eval {k d : ℕ} (r : ℝ)
    (keys : Matrix (Fin k) (Fin d) ℝ) (schedule : List (Fin k))
    (values : Fin k → ℝ) :
    deltaEncoding r keys schedule values = deltaRecallState r keys schedule values := by
  unfold deltaEncoding deltaRecallState
  suffices general : ∀ (initial : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
      (schedule.foldl (fun previous index => deltaWriteLinear r (keys index) index previous)
        initial) values =
      schedule.foldl (fun row i => associationDeltaWrite r (values i) row (keys i))
        (initial values) by
    exact general 0
  induction schedule with
  | nil => intro initial; rfl
  | cons i rest ih =>
    intro initial
    simp only [List.foldl_cons]
    exact ih (deltaWriteLinear r (keys i) i initial)

/-- Exact recovery of arbitrary real assignments using any fixed delta
write schedule and a linear read still requires at least one dimension
per independently recoverable key. -/
theorem keyWidth_ge_of_exact_delta_recall {k d : ℕ} (r : ℝ)
    (keys : Matrix (Fin k) (Fin d) ℝ) (schedule : List (Fin k))
    (read : Matrix (Fin k) (Fin d) ℝ)
    (exactRecall : ∀ values, read *ᵥ deltaRecallState r keys schedule values = values) : k ≤ d := by
  apply keyWidth_ge_of_exact_linear_recall (deltaEncoding r keys schedule).toMatrix' read
  intro values
  rw [LinearMap.toMatrix'_mulVec, deltaEncoding_eval, exactRecall]

end NERVA.Token
