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

/-- A soft write gate interpolates between the unchanged row and the
normalized delta write, including the retention applied by that write. -/
noncomputable def gatedAssociationDeltaWrite {n : ℕ} (a r value : ℝ)
    (row key : Fin n → ℝ) : Fin n → ℝ :=
  associationWrite ((1 - a) + a * r)
    (a * ((value - r * associationRead row key) / associationDeltaDivisor key)) row key

theorem gatedAssociationDeltaWrite_zero {n : ℕ} (r value : ℝ) (row key : Fin n → ℝ) :
    gatedAssociationDeltaWrite 0 r value row key = row := by
  funext i
  simp [gatedAssociationDeltaWrite, associationWrite]

theorem gatedAssociationDeltaWrite_one {n : ℕ} (r value : ℝ) (row key : Fin n → ℝ) :
    gatedAssociationDeltaWrite 1 r value row key = associationDeltaWrite r value row key := by
  simp [gatedAssociationDeltaWrite, associationDeltaWrite]

/-- An orthogonal query sees the effective retention, independently of
the written value. -/
theorem associationRead_gated_delta_orthogonal {n : ℕ} (a r value : ℝ)
    (row key query : Fin n → ℝ) (h : associationRead key query = 0) :
    associationRead (gatedAssociationDeltaWrite a r value row key) query =
      ((1 - a) + a * r) * associationRead row query := by
  unfold gatedAssociationDeltaWrite
  exact associationRead_write_orthogonal _ _ _ _ _ h

/-- Changing only the value of a gated write changes an independent query
in proportion to its overlap with the written key. -/
theorem associationRead_gated_delta_value_difference {n : ℕ} (a r first second : ℝ)
    (row key query : Fin n → ℝ) :
    associationRead (gatedAssociationDeltaWrite a r first row key) query -
      associationRead (gatedAssociationDeltaWrite a r second row key) query =
      (a * (first - second) / associationDeltaDivisor key) * associationRead key query := by
  simp only [gatedAssociationDeltaWrite, associationRead_write, div_eq_mul_inv]
  ring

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

/-- Gated delta update for a positive divisor at least the squared key norm. -/
noncomputable def gatedDeltaWriteWithDivisor {n : ℕ} (a r value divisor : ℝ)
    (row key : Fin n → ℝ) : Fin n → ℝ :=
  associationWrite ((1 - a) + a * r)
    (a * ((value - r * associationRead row key) / divisor)) row key

/-- A shared gate and candidate write contract differences in the previous
row by at least the squared effective retention factor. -/
theorem gatedDeltaWriteWithDivisor_difference_energy {n : ℕ} (a r value divisor : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hr : 0 ≤ r)
    (left right key : Fin n → ℝ)
    (hd : 0 < divisor) (key_le : associationRead key key ≤ divisor) :
    let difference := fun i => left i - right i
    let updated := fun i =>
      gatedDeltaWriteWithDivisor a r value divisor left key i -
      gatedDeltaWriteWithDivisor a r value divisor right key i
    associationRead updated updated ≤ ((1 - a) + a * r) ^ 2 * associationRead difference difference := by
  dsimp only
  let difference := fun i => left i - right i
  let overlap := associationRead difference key
  let carry := (1 - a) + a * r
  let update := a * r
  have hdiff : (fun i => gatedDeltaWriteWithDivisor a r value divisor left key i -
      gatedDeltaWriteWithDivisor a r value divisor right key i) =
      associationWrite carry (-(update * overlap) / divisor) difference key := by
    funext i
    simp only [gatedDeltaWriteWithDivisor, associationWrite, carry, update, difference, overlap,
      associationRead_sub_left]
    field_simp [hd.ne']
    ring
  rw [hdiff, associationWrite_sq]
  change carry ^ 2 * associationRead difference difference +
    2 * carry * (-(update * overlap) / divisor) * overlap +
    (-(update * overlap) / divisor) ^ 2 * associationRead key key ≤ _
  have hu : 0 ≤ update := mul_nonneg ha₀ hr
  have hcu : update ≤ carry := by dsimp [update, carry]; linarith
  have hc : 0 ≤ carry := hu.trans hcu
  have hcoefficient : 0 ≤ 2 * carry * divisor - update * associationRead key key := by
    apply sub_nonneg.mpr
    calc
      update * associationRead key key ≤ update * divisor := mul_le_mul_of_nonneg_left key_le hu
      _ ≤ 2 * carry * divisor := mul_le_mul_of_nonneg_right (by linarith) hd.le
  have hnonnegative : 0 ≤
      update * overlap ^ 2 * (2 * carry * divisor - update * associationRead key key) / divisor ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hu (sq_nonneg _)) hcoefficient) (sq_nonneg _)
  have heq : 2 * carry * (-(update * overlap) / divisor) * overlap +
      (-(update * overlap) / divisor) ^ 2 * associationRead key key =
      -(update * overlap ^ 2 * (2 * carry * divisor - update * associationRead key key) / divisor ^ 2) := by
    field_simp [hd.ne']
    ring
  linarith

/-- A shared gate and candidate write contract differences in the previous
row by at least the squared effective retention factor. -/
theorem gatedAssociationDeltaWrite_difference_energy {n : ℕ} (a r value : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hr : 0 ≤ r)
    (left right key : Fin n → ℝ) :
    let difference := fun i => left i - right i
    let updated := fun i =>
      gatedAssociationDeltaWrite a r value left key i -
      gatedAssociationDeltaWrite a r value right key i
    associationRead updated updated ≤ ((1 - a) + a * r) ^ 2 * associationRead difference difference := by
  exact gatedDeltaWriteWithDivisor_difference_energy a r value (associationDeltaDivisor key)
    ha₀ ha₁ hr left right key (associationDeltaDivisor_pos key) (by simp [associationDeltaDivisor])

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

/-- The clamped divisor used by the full-strength normalized delta write. -/
noncomputable def associationNormalizedDeltaWrite {n : ℕ} (r value : ℝ)
    (row key : Fin n → ℝ) : Fin n → ℝ :=
  associationWrite r
    ((value - r * associationRead row key) / max 1 (associationRead key key)) row key

/-- A unit write key retrieves the new value independently of the old row. -/
theorem associationRead_normalized_delta_unit {n : ℕ} (r value : ℝ)
    (row key : Fin n → ℝ) (unit : associationRead key key = 1) :
    associationRead (associationNormalizedDeltaWrite r value row key) key = value := by
  rw [associationNormalizedDeltaWrite, associationRead_write, unit]
  simp

/-- With retention one, queries orthogonal to the write key are preserved. -/
theorem associationRead_normalized_delta_orthogonal {n : ℕ} (value : ℝ)
    (row key query : Fin n → ℝ) (orthogonal : associationRead key query = 0) :
    associationRead (associationNormalizedDeltaWrite 1 value row key) query =
      associationRead row query := by
  unfold associationNormalizedDeltaWrite
  rw [associationRead_write_orthogonal _ _ _ _ _ orthogonal, one_mul]

/-- At retention one, the difference between the two write orders is
proportional to key overlap, with both corrections evaluated at the same row. -/
theorem associationNormalizedDeltaWrite_order_difference {n : ℕ}
    (first second : ℝ) (row left right : Fin n → ℝ) (i : Fin n) :
    associationNormalizedDeltaWrite 1 second
          (associationNormalizedDeltaWrite 1 first row left) right i -
        associationNormalizedDeltaWrite 1 first
          (associationNormalizedDeltaWrite 1 second row right) left i =
      associationRead left right *
        (((second - associationRead row right) / max 1 (associationRead right right)) /
            max 1 (associationRead left left) * left i -
          ((first - associationRead row left) / max 1 (associationRead left left)) /
            max 1 (associationRead right right) * right i) := by
  unfold associationNormalizedDeltaWrite
  simp only [associationRead_write, associationRead_comm right left, one_mul]
  simp only [associationWrite, one_mul, div_eq_mul_inv]
  ring

/-- With retention one, two full-strength normalized delta writes at
orthogonal keys commute, independently of their lengths and values. -/
theorem associationNormalizedDeltaWrite_comm_of_orthogonal {n : ℕ}
    (first second : ℝ) (row left right : Fin n → ℝ)
    (orthogonal : associationRead left right = 0) :
    associationNormalizedDeltaWrite 1 second
        (associationNormalizedDeltaWrite 1 first row left) right =
      associationNormalizedDeltaWrite 1 first
        (associationNormalizedDeltaWrite 1 second row right) left := by
  have reverse : associationRead right left = 0 := by
    rw [associationRead_comm right left, orthogonal]
  unfold associationNormalizedDeltaWrite
  rw [associationRead_write_orthogonal _ _ _ _ _ orthogonal,
    associationRead_write_orthogonal _ _ _ _ _ reverse]
  funext i
  simp only [associationWrite, one_mul]
  ring

/-- A common full-strength normalized delta write contracts squared row
distance by the squared retention factor. The key need not be normalized. -/
theorem associationNormalizedDeltaWrite_difference_energy {n : ℕ} (r value : ℝ)
    (left right key : Fin n → ℝ) :
    associationDistanceSq (associationNormalizedDeltaWrite r value left key)
      (associationNormalizedDeltaWrite r value right key) ≤
      r ^ 2 * associationDistanceSq left right := by
  let difference := fun i => left i - right i
  let overlap := associationRead difference key
  let divisor := max 1 (associationRead key key)
  have hd : 0 < divisor := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiff : (fun i => associationNormalizedDeltaWrite r value left key i -
      associationNormalizedDeltaWrite r value right key i) =
      associationWrite r (-(r * overlap) / divisor) difference key := by
    funext i
    simp only [associationNormalizedDeltaWrite, associationWrite, difference, overlap,
      ← show divisor = max 1 (associationRead key key) from rfl, associationRead_sub_left]
    field_simp [hd.ne']
    ring
  unfold associationDistanceSq
  rw [hdiff, associationWrite_sq]
  change r ^ 2 * associationRead difference difference +
    2 * r * (-(r * overlap) / divisor) * overlap +
    (-(r * overlap) / divisor) ^ 2 * associationRead key key ≤ _
  have hfactor : 0 ≤ (2 * divisor - associationRead key key) * (r * overlap) ^ 2 := by
    apply mul_nonneg _ (sq_nonneg _)
    linarith [le_max_right 1 (associationRead key key)]
  have heq : 2 * r * (-(r * overlap) / divisor) * overlap +
      (-(r * overlap) / divisor) ^ 2 * associationRead key key =
      -((2 * divisor - associationRead key key) * (r * overlap) ^ 2 / divisor ^ 2) := by
    field_simp [hd.ne']
    ring
  rw [add_assoc, heq]
  exact add_le_of_nonpos_right (neg_nonpos.mpr (div_nonneg hfactor (sq_nonneg _)))

/-- The factor compounds over an arbitrary shared sequence of full-strength
writes. The statement concerns real-valued rows and identical keys and values. -/
theorem associationNormalizedDeltaWrite_fold_distance {n : ℕ} (r : ℝ)
    (writes : List (ℝ × (Fin n → ℝ))) (left right : Fin n → ℝ) :
    let step := fun row (write : ℝ × (Fin n → ℝ)) =>
      associationNormalizedDeltaWrite r write.1 row write.2
    associationDistanceSq (writes.foldl step left) (writes.foldl step right) ≤
      (r ^ 2) ^ writes.length * associationDistanceSq left right := by
  dsimp only
  induction writes generalizing left right with
  | nil => simp
  | cons write rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih _ _).trans ?_
    rw [pow_succ (r ^ 2) rest.length, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (associationNormalizedDeltaWrite_difference_energy r write.1 left right write.2)
      (pow_nonneg (sq_nonneg r) _)

end NERVA.Token
