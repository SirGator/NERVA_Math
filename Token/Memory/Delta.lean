import Token.Memory.Associative

namespace NERVA.Token

/-- Smooth divisor used by the normalized delta write. -/
def associationDeltaDivisor {n : ℕ} (key : Fin n → ℝ) : ℝ :=
  1 + associationRead key key

theorem associationRead_self_nonneg {n : ℕ} (row : Fin n → ℝ) :
    0 ≤ associationRead row row :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (row i)

theorem associationDeltaDivisor_pos {n : ℕ} (key : Fin n → ℝ) :
    0 < associationDeltaDivisor key := by
  unfold associationDeltaDivisor
  linarith [associationRead_self_nonneg key]

/-- Retain the previous matrix row and correct its prediction on the
written key, using the same scalar coordinate convention as additive write. -/
noncomputable def associationDeltaWrite {n : ℕ} (r value : ℝ) (row key : Fin n → ℝ) :
    Fin n → ℝ :=
  associationWrite r ((value - r * associationRead row key) / associationDeltaDivisor key) row key

/-- The residual on the written key is divided by one plus its squared norm. -/
theorem associationRead_delta_residual {n : ℕ} (r value : ℝ) (row key : Fin n → ℝ) :
    value - associationRead (associationDeltaWrite r value row key) key =
      (value - r * associationRead row key) / associationDeltaDivisor key := by
  rw [associationDeltaWrite, associationRead_write]
  unfold associationDeltaDivisor
  have hd : 1 + associationRead key key ≠ 0 := (associationDeltaDivisor_pos key).ne'
  field_simp [hd]
  ring

/-- A query orthogonal to the key sees only the retention step. -/
theorem associationRead_delta_orthogonal {n : ℕ} (r value : ℝ)
    (row key query : Fin n → ℝ) (h : associationRead key query = 0) :
    associationRead (associationDeltaWrite r value row key) query =
      r * associationRead row query := by
  unfold associationDeltaWrite
  exact associationRead_write_orthogonal _ _ _ _ _ h

private theorem associationRead_comm {n : ℕ} (left right : Fin n → ℝ) :
    associationRead left right = associationRead right left := by
  unfold associationRead
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem associationRead_sub_left {n : ℕ} (left right key : Fin n → ℝ) :
    associationRead (fun i => left i - right i) key =
      associationRead left key - associationRead right key := by
  simp only [associationRead, sub_mul, Finset.sum_sub_distrib]

private theorem associationWrite_sq {n : ℕ} (r v : ℝ) (row key : Fin n → ℝ) :
    associationRead (associationWrite r v row key) (associationWrite r v row key) =
      r ^ 2 * associationRead row row + 2 * r * v * associationRead row key +
        v ^ 2 * associationRead key key := by
  rw [associationRead_write]
  rw [associationRead_comm row, associationRead_comm key]
  rw [associationRead_write, associationRead_write]
  rw [associationRead_comm key row]
  ring

/-- With the same write on both states, the delta step contracts
their squared distance by at least the squared retention factor.
The removed energy is a nonnegative multiple of the squared
projection of the previous difference onto the key. -/
theorem associationDeltaWrite_difference_energy {n : ℕ} (r value : ℝ)
    (left right key : Fin n → ℝ) :
    let difference := fun i => left i - right i
    let updated := fun i => associationDeltaWrite r value left key i -
      associationDeltaWrite r value right key i
    associationRead updated updated ≤ r ^ 2 * associationRead difference difference := by
  dsimp only
  let difference := fun i => left i - right i
  let overlap := associationRead difference key
  let divisor := associationDeltaDivisor key
  have hd : 0 < divisor := associationDeltaDivisor_pos key
  have hdiff : (fun i => associationDeltaWrite r value left key i -
      associationDeltaWrite r value right key i) =
      associationWrite r (-(r * overlap) / divisor) difference key := by
    funext i
    simp only [associationDeltaWrite, associationWrite, difference, overlap, divisor,
      associationRead_sub_left]
    field_simp [(associationDeltaDivisor_pos key).ne']
    ring
  rw [hdiff, associationWrite_sq]
  change r ^ 2 * associationRead difference difference +
      2 * r * (-(r * overlap) / divisor) * overlap +
      (-(r * overlap) / divisor) ^ 2 * associationRead key key ≤ _
  have hfactor : 0 ≤ (2 + associationRead key key) * (r * overlap) ^ 2 :=
    mul_nonneg (by linarith [associationRead_self_nonneg key]) (sq_nonneg _)
  have heq : 2 * r * (-(r * overlap) / divisor) * overlap +
      (-(r * overlap) / divisor) ^ 2 * associationRead key key =
      -((2 + associationRead key key) * (r * overlap) ^ 2 / divisor ^ 2) := by
    dsimp [divisor, associationDeltaDivisor] at *
    field_simp [hd.ne']
    ring
  rw [add_assoc, heq]
  exact add_le_of_nonpos_right (neg_nonpos.mpr (div_nonneg hfactor (sq_nonneg _)))

/-- Squared Euclidean distance between two rows of associative state. -/
def associationDistanceSq {n : ℕ} (left right : Fin n → ℝ) : ℝ :=
  let difference := fun i => left i - right i
  associationRead difference difference

/-- Along two trajectories driven by the same writes, an initial
difference decays geometrically whenever the retention magnitude is
less than one. The keys and values may change at each step. -/
theorem associationDeltaWrite_fold_distance {n : ℕ} (r : ℝ)
    (writes : List (ℝ × (Fin n → ℝ))) (left right : Fin n → ℝ) :
    let step := fun row (write : ℝ × (Fin n → ℝ)) =>
      associationDeltaWrite r write.1 row write.2
    associationDistanceSq (writes.foldl step left) (writes.foldl step right) ≤
      (r ^ 2) ^ writes.length * associationDistanceSq left right := by
  dsimp only
  induction writes generalizing left right with
  | nil => simp
  | cons write rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih _ _).trans ?_
    have hstep := associationDeltaWrite_difference_energy r write.1 left right write.2
    change associationDistanceSq (associationDeltaWrite r write.1 left write.2)
      (associationDeltaWrite r write.1 right write.2) ≤ r ^ 2 * associationDistanceSq left right
      at hstep
    rw [pow_succ (r ^ 2) rest.length, mul_assoc]
    exact mul_le_mul_of_nonneg_left hstep (pow_nonneg (sq_nonneg r) _)

open Function in
/-- Repeated writes of the same value at unit retention contract the
residual on that key by the inverse delta divisor at every write. -/
theorem repeated_delta_residual {n : ℕ} (value : ℝ) (row key : Fin n → ℝ)
    (writes : ℕ) :
    value - associationRead ((fun state => associationDeltaWrite 1 value state key)^[writes] row) key =
      (associationDeltaDivisor key)⁻¹ ^ writes * (value - associationRead row key) := by
  induction writes with
  | zero => simp
  | succ writes ih =>
    rw [Function.iterate_succ_apply', associationRead_delta_residual, one_mul, ih, pow_succ]
    rw [div_eq_mul_inv]
    ring

open Function in
/-- At unit retention two histories with different initial predictions
retain that difference after any number of identical additive writes. -/
theorem repeated_additive_preserves_read_difference {n : ℕ} (value : ℝ)
    (left right key : Fin n → ℝ) (writes : ℕ) :
    associationRead ((fun state => associationWrite 1 value state key)^[writes] left) key -
      associationRead ((fun state => associationWrite 1 value state key)^[writes] right) key =
      associationRead left key - associationRead right key := by
  induction writes with
  | zero => simp
  | succ writes ih =>
    simp only [Function.iterate_succ_apply', associationRead_write, one_mul]
    linarith only [ih]

open Function in
/-- Repeated updates of an orthogonal key change this query only through
the shared retention factor. At unit retention its read is unchanged. -/
theorem repeated_delta_orthogonal_read {n : ℕ} (r value : ℝ)
    (row key query : Fin n → ℝ) (orthogonal : associationRead key query = 0)
    (writes : ℕ) :
    associationRead ((fun state => associationDeltaWrite r value state key)^[writes] row) query =
      r ^ writes * associationRead row query := by
  induction writes with
  | zero => simp
  | succ writes ih =>
    rw [Function.iterate_succ_apply', associationRead_delta_orthogonal _ _ _ _ _ orthogonal,
      ih, pow_succ]
    ring

end NERVA.Token
