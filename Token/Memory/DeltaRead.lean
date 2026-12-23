import Token.Memory.Delta

namespace NERVA.Token

/-- History distance bounds the difference in a fixed associative query. -/
theorem associationRead_difference_sq_le {n : ℕ} (left right query : Fin n → ℝ) :
    (associationRead left query - associationRead right query) ^ 2 ≤
      associationDistanceSq left right * associationRead query query := by
  convert Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => left i - right i) query using 1
  · simp only [associationRead, sub_mul, Finset.sum_sub_distrib]
  · simp only [associationDistanceSq, associationRead, pow_two]

/-- From an empty row, a single clamped delta write with a unit key
contributes the gated value multiplied by key-query overlap. -/
theorem gatedNormalizedDeltaRead_single_empty {n : ℕ} (retention gate value : ℝ)
    (key query : Fin n → ℝ) (unit : associationRead key key = 1) :
    associationRead
      (gatedDeltaWriteWithDivisor gate retention value (max 1 (associationRead key key))
        (fun _ => 0) key) query =
      gate * value * associationRead key query := by
  have zero_read (address : Fin n → ℝ) :
      associationRead (fun _ => 0) address = 0 := by simp [associationRead]
  simp [gatedDeltaWriteWithDivisor, associationRead_write, zero_read, unit]

/-- Reading with the written key removes the overlap factor in the
single-write control. No intervening writes are assumed. -/
theorem gatedNormalizedDeltaRead_single_aligned {n : ℕ} (retention gate value : ℝ)
    (key : Fin n → ℝ) (unit : associationRead key key = 1) :
    associationRead
      (gatedDeltaWriteWithDivisor gate retention value (max 1 (associationRead key key))
        (fun _ => 0) key) key = gate * value := by
  rw [gatedNormalizedDeltaRead_single_empty retention gate value key key unit, unit, mul_one]

/-- At unit retention a shared write changes a read difference only
through the histories' discrepancy on the write key and its overlap
with the query. The shared incoming value cancels. -/
theorem gatedNormalizedDeltaRead_unit_retention_difference {n : ℕ} (gate value : ℝ)
    (left right key query : Fin n → ℝ) (unit : associationRead key key = 1) :
    let write := fun row =>
      gatedDeltaWriteWithDivisor gate 1 value (max 1 (associationRead key key)) row key
    associationRead (write left) query - associationRead (write right) query =
      (associationRead left query - associationRead right query) -
        gate * (associationRead left key - associationRead right key) *
          associationRead key query := by
  simp only [gatedDeltaWriteWithDivisor, associationRead_write, unit, max_self,
    mul_one, one_mul, div_one]
  ring

/-- The gate-weighted squared overlap is the fractional one-step loss
of a discrepancy initially aligned with the unit query. -/
theorem gatedNormalizedDeltaRead_aligned_difference_overlap {n : ℕ}
    (gate value amount : ℝ) (left right key query : Fin n → ℝ)
    (key_unit : associationRead key key = 1) (query_unit : associationRead query query = 1)
    (aligned : ∀ i, left i - right i = amount * query i) :
    let write := fun row =>
      gatedDeltaWriteWithDivisor gate 1 value (max 1 (associationRead key key)) row key
    associationRead (write left) query - associationRead (write right) query =
      (1 - gate * associationRead key query ^ 2) * amount := by
  have discrepancy (address : Fin n → ℝ) :
      associationRead left address - associationRead right address =
        amount * associationRead query address := by
    simp only [associationRead, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← sub_mul, aligned, mul_assoc]
  have symmetric : associationRead query key = associationRead key query := by
    simp only [associationRead, mul_comm (query _)]
  dsimp only
  rw [gatedNormalizedDeltaRead_unit_retention_difference gate value left right key query key_unit,
    discrepancy query, discrepancy key, query_unit, symmetric]
  ring

/-- A unit-key delta update interpolates on its own address even at unit
retention, so a fully open write replaces the previous aligned read. -/
theorem gatedNormalizedDeltaRead_unit_retention_aligned {n : ℕ} (gate value : ℝ)
    (row key : Fin n → ℝ) (unit : associationRead key key = 1) :
    associationRead
      (gatedDeltaWriteWithDivisor gate 1 value (max 1 (associationRead key key)) row key)
      key = (1 - gate) * associationRead row key + gate * value := by
  simp only [gatedDeltaWriteWithDivisor, associationRead_write, unit, max_self,
    mul_one, one_mul, div_one]
  ring

/-- Additive writes with the same keys, values and gates cancel in a read
difference. Only the product of effective retention factors remains. -/
theorem gatedAdditiveRead_fold_difference {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × ℝ × (Fin n → ℝ))) (left right query : Fin n → ℝ) :
    let gain := fun gate : ℝ => (1 - gate) + gate * retention
    let step := fun row (write : ℝ × ℝ × (Fin n → ℝ)) =>
      associationWrite (gain write.1) (write.1 * write.2.1) row write.2.2
    associationRead (writes.foldl step left) query -
        associationRead (writes.foldl step right) query =
      (writes.map fun write => gain write.1).prod *
        (associationRead left query - associationRead right query) := by
  dsimp only
  induction writes generalizing left right with
  | nil => simp
  | cons write rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih, associationRead_write, associationRead_write]
    ring

/-- A bound on each gated additive entry survives arbitrarily many writes
when the magnitude of the incoming ungated outer-product entry is at most
the gap between the entry bound and the retained entry bound. -/
theorem gatedAdditiveWrite_fold_entry_bound {n : ℕ} (retention bound : ℝ)
    (writes : List (ℝ × ℝ × (Fin n → ℝ))) (initial : Fin n → ℝ) (index : Fin n)
    (retention_nonneg : 0 ≤ retention) (initial_bounded : |initial index| ≤ bound)
    (valid : ∀ write ∈ writes,
      (0 ≤ write.1 ∧ write.1 ≤ 1) ∧ |write.2.1 * write.2.2 index| ≤ (1 - retention) * bound) :
    let step := fun row (write : ℝ × ℝ × (Fin n → ℝ)) =>
      associationWrite ((1 - write.1) + write.1 * retention) (write.1 * write.2.1) row write.2.2
    |(writes.foldl step initial) index| ≤ bound := by
  dsimp only
  induction writes generalizing initial with
  | nil => exact initial_bounded
  | cons write rest ih =>
    obtain ⟨⟨gate_nonneg, gate_le_one⟩, incoming_bounded⟩ :=
      valid write (List.mem_cons_self ..)
    have gain_nonneg : 0 ≤ (1 - write.1) + write.1 * retention :=
      add_nonneg (sub_nonneg.mpr gate_le_one) (mul_nonneg gate_nonneg retention_nonneg)
    simp only [List.foldl_cons]
    apply ih
    · unfold associationWrite
      rw [mul_assoc (write.1)]
      calc
        _ ≤ |((1 - write.1) + write.1 * retention) * initial index| +
            |write.1 * (write.2.1 * write.2.2 index)| := abs_add_le _ _
        _ ≤ ((1 - write.1) + write.1 * retention) * bound +
            write.1 * ((1 - retention) * bound) := by
          rw [abs_mul, abs_mul, abs_of_nonneg gain_nonneg, abs_of_nonneg gate_nonneg]
          exact add_le_add (mul_le_mul_of_nonneg_left initial_bounded gain_nonneg)
            (mul_le_mul_of_nonneg_left incoming_bounded gate_nonneg)
        _ = bound := by ring
    · intro entry member
      exact valid entry (List.mem_cons_of_mem _ member)

/-- Arbitrary shared keys and values preserve at most the product of the
squared effective retention factors in the state difference. -/
theorem gatedDeltaWriteWithDivisor_fold_distance {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × ℝ × (Fin n → ℝ))) (left right : Fin n → ℝ)
    (divisor : (Fin n → ℝ) → ℝ)
    (divisor_pos : ∀ key, 0 < divisor key)
    (key_le : ∀ key, associationRead key key ≤ divisor key)
    (retention_nonneg : 0 ≤ retention)
    (valid : ∀ write ∈ writes, 0 ≤ write.1 ∧ write.1 ≤ 1) :
    let step := fun row (write : ℝ × ℝ × (Fin n → ℝ)) =>
      gatedDeltaWriteWithDivisor write.1 retention write.2.1 (divisor write.2.2) row write.2.2
    associationDistanceSq (writes.foldl step left) (writes.foldl step right) ≤
      ((writes.map fun write => ((1 - write.1) + write.1 * retention) ^ 2).prod) *
        associationDistanceSq left right := by
  dsimp only
  induction writes generalizing left right with
  | nil => simp
  | cons write rest ih =>
    have gate := valid write (List.mem_cons_self ..)
    have tail := fun entry member => valid entry (List.mem_cons_of_mem write member)
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    refine (ih _ _ tail).trans ?_
    have factor_nonneg :
        0 ≤ (rest.map fun entry => ((1 - entry.1) + entry.1 * retention) ^ 2).prod := by
      apply List.prod_nonneg
      intro factor member
      obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
      exact sq_nonneg ((1 - entry.1) + entry.1 * retention)
    have step := gatedDeltaWriteWithDivisor_difference_energy write.1 retention write.2.1 (divisor write.2.2)
      gate.1 gate.2 retention_nonneg left right write.2.2 (divisor_pos _) (key_le _)
    simpa only [associationDistanceSq, ← mul_assoc, mul_comm _ (((1 - write.1) + write.1 * retention) ^ 2)] using
      mul_le_mul_of_nonneg_left step factor_nonneg

/-- Arbitrary shared keys and values preserve at most the product of the
squared effective retention factors in the state difference. -/
theorem gatedAssociationDeltaWrite_fold_distance {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × ℝ × (Fin n → ℝ))) (left right : Fin n → ℝ)
    (retention_nonneg : 0 ≤ retention)
    (valid : ∀ write ∈ writes, 0 ≤ write.1 ∧ write.1 ≤ 1) :
    let step := fun row (write : ℝ × ℝ × (Fin n → ℝ)) =>
      gatedAssociationDeltaWrite write.1 retention write.2.1 row write.2.2
    associationDistanceSq (writes.foldl step left) (writes.foldl step right) ≤
      ((writes.map fun write => ((1 - write.1) + write.1 * retention) ^ 2).prod) *
        associationDistanceSq left right := by
  exact gatedDeltaWriteWithDivisor_fold_distance retention writes left right associationDeltaDivisor
    associationDeltaDivisor_pos (by intro key; simp [associationDeltaDivisor]) retention_nonneg valid

/-- The retained difference bounds the read at any fixed shared query. -/
theorem gatedDeltaReadWithDivisor_fold_difference_sq_le {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × ℝ × (Fin n → ℝ))) (left right query : Fin n → ℝ)
    (divisor : (Fin n → ℝ) → ℝ)
    (divisor_pos : ∀ key, 0 < divisor key)
    (key_le : ∀ key, associationRead key key ≤ divisor key)
    (retention_nonneg : 0 ≤ retention)
    (valid : ∀ write ∈ writes, 0 ≤ write.1 ∧ write.1 ≤ 1) :
    let step := fun row (write : ℝ × ℝ × (Fin n → ℝ)) =>
      gatedDeltaWriteWithDivisor write.1 retention write.2.1 (divisor write.2.2) row write.2.2
    (associationRead (writes.foldl step left) query -
        associationRead (writes.foldl step right) query) ^ 2 ≤
      ((writes.map fun write => ((1 - write.1) + write.1 * retention) ^ 2).prod) *
        associationDistanceSq left right * associationRead query query := by
  dsimp only
  exact (associationRead_difference_sq_le _ _ _).trans
    (mul_le_mul_of_nonneg_right
      (gatedDeltaWriteWithDivisor_fold_distance retention writes left right divisor divisor_pos key_le retention_nonneg valid)
      (associationRead_self_nonneg query))

/-- The retained difference bounds the read at any fixed shared query. -/
theorem gatedAssociationDeltaRead_fold_difference_sq_le {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × ℝ × (Fin n → ℝ))) (left right query : Fin n → ℝ)
    (retention_nonneg : 0 ≤ retention)
    (valid : ∀ write ∈ writes, 0 ≤ write.1 ∧ write.1 ≤ 1) :
    let step := fun row (write : ℝ × ℝ × (Fin n → ℝ)) =>
      gatedAssociationDeltaWrite write.1 retention write.2.1 row write.2.2
    (associationRead (writes.foldl step left) query -
        associationRead (writes.foldl step right) query) ^ 2 ≤
      ((writes.map fun write => ((1 - write.1) + write.1 * retention) ^ 2).prod) *
        associationDistanceSq left right * associationRead query query := by
  exact gatedDeltaReadWithDivisor_fold_difference_sq_le retention writes left right query associationDeltaDivisor
    associationDeltaDivisor_pos (by intro key; simp [associationDeltaDivisor]) retention_nonneg valid

/-- Under a common write suffix, a subsequent shared read can retain at
most a geometric fraction of the initial state difference. The bound is
for the real-valued associative map, with no restriction on the shared
keys or values. -/
theorem associationDeltaRead_fold_difference_sq_le {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × (Fin n → ℝ))) (left right query : Fin n → ℝ) :
    let step := fun row (write : ℝ × (Fin n → ℝ)) =>
      associationDeltaWrite retention write.1 row write.2
    (associationRead (writes.foldl step left) query -
        associationRead (writes.foldl step right) query) ^ 2 ≤
      (retention ^ 2) ^ writes.length * associationDistanceSq left right *
        associationRead query query := by
  dsimp only
  refine (associationRead_difference_sq_le _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (associationDeltaWrite_fold_distance retention writes left right)
    (associationRead_self_nonneg query)

/-- Orthogonal writes leave the retention-only expression exact for a
fixed query, even when the keys and values vary over the suffix. -/
theorem associationDeltaRead_fold_orthogonal {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × (Fin n → ℝ))) (initial query : Fin n → ℝ)
    (orthogonal : ∀ write ∈ writes, associationRead write.2 query = 0) :
    let step := fun row (write : ℝ × (Fin n → ℝ)) =>
      associationDeltaWrite retention write.1 row write.2
    associationRead (writes.foldl step initial) query =
      retention ^ writes.length * associationRead initial query := by
  dsimp only
  induction writes generalizing initial with
  | nil => simp
  | cons write rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih _ (fun entry member => orthogonal entry (List.mem_cons_of_mem _ member)),
      associationRead_delta_orthogonal retention write.1 initial write.2 query
        (orthogonal write (List.mem_cons_self ..)), pow_succ, mul_assoc]

/-- Each orthogonal gated write multiplies the read only by its effective
retention. The list records each realized correction coefficient. -/
theorem associationRead_gated_write_fold_orthogonal {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × ℝ × (Fin n → ℝ))) (initial query : Fin n → ℝ)
    (orthogonal : ∀ write ∈ writes, associationRead write.2.2 query = 0) :
    let gain := fun gate : ℝ => (1 - gate) + gate * retention
    let step := fun row (write : ℝ × ℝ × (Fin n → ℝ)) =>
      associationWrite (gain write.1) write.2.1 row write.2.2
    associationRead (writes.foldl step initial) query =
      (writes.map fun write => gain write.1).prod * associationRead initial query := by
  dsimp only
  induction writes generalizing initial with
  | nil => simp
  | cons write rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih _ (fun entry member => orthogonal entry (List.mem_cons_of_mem _ member)),
      associationRead_write_orthogonal _ _ _ _ _ (orthogonal write (List.mem_cons_self ..))]
    ring

/-- The cumulative gate mass supplies an upper bound on the retention
product. For orthogonal writes this bounds the retained fraction of a read. -/
theorem gatedRetention_prod_le_exp_neg (retention : ℝ) (gates : List ℝ)
    (retention_nonneg : 0 ≤ retention)
    (valid : ∀ gate ∈ gates, 0 ≤ gate ∧ gate ≤ 1) :
    (gates.map fun gate => (1 - gate) + gate * retention).prod ≤
      Real.exp (-(1 - retention) * gates.sum) := by
  induction gates with
  | nil => simp
  | cons gate rest ih =>
    have gate_valid := valid gate (List.mem_cons_self ..)
    have gain_nonneg : 0 ≤ (1 - gate) + gate * retention :=
      add_nonneg (sub_nonneg.mpr gate_valid.2) (mul_nonneg gate_valid.1 retention_nonneg)
    have step : (1 - gate) + gate * retention ≤ Real.exp (-(1 - retention) * gate) := by
      calc
        (1 - gate) + gate * retention = -(1 - retention) * gate + 1 := by ring
        _ ≤ Real.exp (-(1 - retention) * gate) := Real.add_one_le_exp _
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [mul_add, Real.exp_add]
    exact (mul_le_mul_of_nonneg_left
      (ih (fun g member => valid g (List.mem_cons_of_mem _ member))) gain_nonneg).trans
      (mul_le_mul_of_nonneg_right step (Real.exp_pos _).le)

/-- The measured sum of gate strengths bounds the remaining squared read
difference when both histories share the subsequent keys, values and gates.
Keys need not be orthogonal to the query. -/
theorem gatedDeltaReadWithDivisor_fold_difference_sq_le_gate_sum {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × ℝ × (Fin n → ℝ))) (left right query : Fin n → ℝ)
    (divisor : (Fin n → ℝ) → ℝ)
    (divisor_pos : ∀ key, 0 < divisor key)
    (key_le : ∀ key, associationRead key key ≤ divisor key)
    (retention_nonneg : 0 ≤ retention)
    (valid : ∀ write ∈ writes, 0 ≤ write.1 ∧ write.1 ≤ 1) :
    let step := fun row (write : ℝ × ℝ × (Fin n → ℝ)) =>
      gatedDeltaWriteWithDivisor write.1 retention write.2.1 (divisor write.2.2) row write.2.2
    (associationRead (writes.foldl step left) query -
        associationRead (writes.foldl step right) query) ^ 2 ≤
      Real.exp (-(1 - retention) * (writes.map Prod.fst).sum) ^ 2 *
        associationDistanceSq left right * associationRead query query := by
  dsimp only
  let gates := writes.map Prod.fst
  let gain := fun gate : ℝ => (1 - gate) + gate * retention
  have gates_valid : ∀ gate ∈ gates, 0 ≤ gate ∧ gate ≤ 1 := by
    intro gate member
    change gate ∈ writes.map Prod.fst at member
    obtain ⟨write, in_writes, rfl⟩ := List.mem_map.mp member
    exact valid write in_writes
  have product_nonneg : 0 ≤ (gates.map gain).prod := by
    apply List.prod_nonneg
    intro factor member
    obtain ⟨gate, in_gates, rfl⟩ := List.mem_map.mp member
    obtain ⟨lower, upper⟩ := gates_valid gate in_gates
    exact add_nonneg (sub_nonneg.mpr upper) (mul_nonneg lower retention_nonneg)
  have square_product (values : List ℝ) :
      (values.map fun value => value ^ 2).prod = values.prod ^ 2 := by
    induction values with
    | nil => simp
    | cons value rest ih => simp [ih, mul_pow]
  have factors :
      (writes.map fun write => (gain write.1) ^ 2).prod = (gates.map gain).prod ^ 2 := by
    simpa only [gates, List.map_map, Function.comp_def] using square_product (gates.map gain)
  have bound := gatedRetention_prod_le_exp_neg retention gates retention_nonneg gates_valid
  have squared_bound :
      (gates.map gain).prod ^ 2 ≤ Real.exp (-(1 - retention) * gates.sum) ^ 2 := by
    have exponential_nonneg := (Real.exp_pos (-(1 - retention) * gates.sum)).le
    simpa only [pow_two] using mul_le_mul bound bound product_nonneg exponential_nonneg
  refine (gatedDeltaReadWithDivisor_fold_difference_sq_le
    retention writes left right query divisor divisor_pos key_le retention_nonneg valid).trans ?_
  change (writes.map fun write => (gain write.1) ^ 2).prod *
    associationDistanceSq left right * associationRead query query ≤ _
  rw [factors]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right squared_bound (associationRead_self_nonneg _))
    (associationRead_self_nonneg _)

/-- The measured sum of gate strengths bounds the remaining squared read
difference when both histories share the subsequent keys, values and gates.
Keys need not be orthogonal to the query. -/
theorem gatedAssociationDeltaRead_fold_difference_sq_le_gate_sum {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × ℝ × (Fin n → ℝ))) (left right query : Fin n → ℝ)
    (retention_nonneg : 0 ≤ retention)
    (valid : ∀ write ∈ writes, 0 ≤ write.1 ∧ write.1 ≤ 1) :
    let step := fun row (write : ℝ × ℝ × (Fin n → ℝ)) =>
      gatedAssociationDeltaWrite write.1 retention write.2.1 row write.2.2
    (associationRead (writes.foldl step left) query -
        associationRead (writes.foldl step right) query) ^ 2 ≤
      Real.exp (-(1 - retention) * (writes.map Prod.fst).sum) ^ 2 *
        associationDistanceSq left right * associationRead query query := by
  exact gatedDeltaReadWithDivisor_fold_difference_sq_le_gate_sum retention writes left right query associationDeltaDivisor
    associationDeltaDivisor_pos (by intro key; simp [associationDeltaDivisor]) retention_nonneg valid

/-- Specialization to the clamped divisor used by the NormalizedDelta readout. -/
theorem gatedAssociationNormalizedDeltaRead_fold_difference_sq_le_gate_sum {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × ℝ × (Fin n → ℝ))) (left right query : Fin n → ℝ)
    (retention_nonneg : 0 ≤ retention)
    (valid : ∀ write ∈ writes, 0 ≤ write.1 ∧ write.1 ≤ 1) :
    let step := fun row (write : ℝ × ℝ × (Fin n → ℝ)) =>
      gatedDeltaWriteWithDivisor write.1 retention write.2.1
        (max 1 (associationRead write.2.2 write.2.2)) row write.2.2
    (associationRead (writes.foldl step left) query -
        associationRead (writes.foldl step right) query) ^ 2 ≤
      Real.exp (-(1 - retention) * (writes.map Prod.fst).sum) ^ 2 *
        associationDistanceSq left right * associationRead query query := by
  exact gatedDeltaReadWithDivisor_fold_difference_sq_le_gate_sum retention writes left right query (fun key => max 1 (associationRead key key))
    (fun _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (fun _ => le_max_right _ _) retention_nonneg valid

/-- A value substitution changes the final read by the initial key-query
overlap times the retention of a shared suffix orthogonal to the query. -/
theorem associationDeltaRead_fold_value_difference_orthogonal {n : ℕ}
    (retention gate first second : ℝ) (row initialKey query : Fin n → ℝ)
    (writes : List (ℝ × (Fin n → ℝ)))
    (orthogonal : ∀ write ∈ writes, associationRead write.2 query = 0) :
    let step := fun state (write : ℝ × (Fin n → ℝ)) =>
      associationDeltaWrite retention write.1 state write.2
    associationRead (writes.foldl step (gatedAssociationDeltaWrite gate retention first row initialKey)) query -
      associationRead (writes.foldl step (gatedAssociationDeltaWrite gate retention second row initialKey)) query =
      retention ^ writes.length *
        ((gate * (first - second) / associationDeltaDivisor initialKey) * associationRead initialKey query) := by
  dsimp only
  rw [associationDeltaRead_fold_orthogonal retention writes _ query orthogonal,
    associationDeltaRead_fold_orthogonal retention writes _ query orthogonal,
    ← mul_sub, associationRead_gated_delta_value_difference]

/-- With a query of squared norm at most one, the raw read difference
has no larger squared magnitude than the retained state distance. -/
theorem associationDeltaRead_unit_query_bound {n : ℕ} (retention : ℝ)
    (writes : List (ℝ × (Fin n → ℝ))) (left right query : Fin n → ℝ)
    (normalized : associationRead query query ≤ 1) :
    let step := fun row (write : ℝ × (Fin n → ℝ)) =>
      associationDeltaWrite retention write.1 row write.2
    (associationRead (writes.foldl step left) query -
        associationRead (writes.foldl step right) query) ^ 2 ≤
      (retention ^ 2) ^ writes.length * associationDistanceSq left right := by
  dsimp only
  refine (associationDeltaRead_fold_difference_sq_le retention writes left right query).trans ?_
  exact mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg (sq_nonneg _) _) (associationRead_self_nonneg _)) normalized

/-- The immediate features are shared. Interpolation scales the
squared historical contribution by the squared readout mix. -/
theorem associationDeltaRead_mixed_difference_sq_le {n : ℕ} (retention mix base : ℝ)
    (writes : List (ℝ × (Fin n → ℝ))) (left right query : Fin n → ℝ)
    (normalized : associationRead query query ≤ 1) :
    let step := fun row (write : ℝ × (Fin n → ℝ)) =>
      associationDeltaWrite retention write.1 row write.2
    ((1 - mix) * base + mix * associationRead (writes.foldl step left) query -
        ((1 - mix) * base + mix * associationRead (writes.foldl step right) query)) ^ 2 ≤
      mix ^ 2 * ((retention ^ 2) ^ writes.length * associationDistanceSq left right) := by
  dsimp only
  rw [show ∀ x y : ℝ, ((1 - mix) * base + mix * x - ((1 - mix) * base + mix * y)) ^ 2 =
      mix ^ 2 * (x - y) ^ 2 by intros; ring]
  exact mul_le_mul_of_nonneg_left
    (associationDeltaRead_unit_query_bound retention writes left right query normalized)
    (sq_nonneg _)

/-- The row-wise mixed bound also controls the squared output-vector
distance using the initial squared Frobenius distance between matrices. -/
theorem associationDeltaRead_mixed_matrix_difference_sq_le {d n : ℕ}
    (retention mix : ℝ) (base : Fin d → ℝ)
    (writes : List ((Fin d → ℝ) × (Fin n → ℝ)))
    (left right : Fin d → Fin n → ℝ) (query : Fin n → ℝ)
    (normalized : associationRead query query ≤ 1) :
    let output := fun (state : Fin d → Fin n → ℝ) i =>
      (1 - mix) * base i + mix * associationRead
        (writes.foldl (fun row (write : (Fin d → ℝ) × (Fin n → ℝ)) =>
          associationDeltaWrite retention (write.1 i) row write.2) (state i)) query
    (∑ i, (output left i - output right i) ^ 2) ≤
      mix ^ 2 * ((retention ^ 2) ^ writes.length *
        ∑ i, associationDistanceSq (left i) (right i)) := by
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have mapped := associationDeltaRead_mixed_difference_sq_le retention mix (base i)
    (writes.map fun write => (write.1 i, write.2)) (left i) (right i) query normalized
  simpa only [List.foldl_map, List.length_map, Function.comp_def] using mapped

end NERVA.Token
