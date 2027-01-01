module

public import Research.LocalDynamics.TraceMoment

@[expose] public section

/-! E-29 models a balanced panel of three-bit histories with sixteen
copies of each history. Corruptions may differ between copies. -/
namespace Research.LocalDynamics.DelayBoundary

open scoped BigOperators

abbrev History := TraceMoment.ThreeBitHistory
abbrev Sample := History × Fin 16

theorem sample_count : Fintype.card Sample = 128 := by simp

def hamming {α : Type*} [Fintype α] (left right : α → Bool) : ℕ :=
  ∑ sample : α, if left sample = right sample then 0 else 1

theorem hamming_symm {α : Type*} [Fintype α] (left right : α → Bool) :
    hamming left right = hamming right left := by
  unfold hamming
  apply Finset.sum_congr rfl
  intro sample _
  by_cases same : left sample = right sample
  · simp [same]
  · simp [same, Ne.symm same]

theorem hamming_triangle {α : Type*} [Fintype α] (left middle right : α → Bool) :
    hamming left right ≤ hamming left middle + hamming middle right := by
  unfold hamming
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro sample _
  cases left sample <;> cases middle sample <;> cases right sample <;> decide

/-- Multiplicity is factored out before counting the eight histories. -/
theorem hamming_repeated (left right : History → Bool) :
    hamming (fun sample : Sample => left sample.1) (fun sample : Sample => right sample.1) =
      16 * hamming left right := by
  unfold hamming
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro history _
  by_cases same : left history = right history <;> simp [same]

def reading (delay : Fin 3) (sample : Sample) : Bool :=
  sample.1 delay

theorem true_count (delay : Fin 3) :
    hamming (reading delay) (fun _ => false) = 64 := by
  change hamming (fun sample : Sample => sample.1 delay) (fun _ => false) = 64
  rw [hamming_repeated (fun history => history delay) (fun _ => false)]
  fin_cases delay <;> decide

theorem distinct_delays_distance {i j : Fin 3} (distinct : i ≠ j) :
    hamming (reading i) (reading j) = 64 := by
  unfold reading
  rw [hamming_repeated (fun history => history i) (fun history => history j)]
  fin_cases i <;> fin_cases j <;> first | exact (distinct rfl).elim | decide

/-- Two different lags cannot both lie within 31 mismatches of any
reference, even when individual copies are corrupted independently. -/
theorem unique_with_at_most_31_errors {i j : Fin 3} (observed : Sample → Bool)
    (hi : hamming (reading i) observed ≤ 31)
    (hj : hamming (reading j) observed ≤ 31) : i = j := by
  by_contra distinct
  have triangle := hamming_triangle (reading i) observed (reading j)
  rw [distinct_delays_distance distinct, hamming_symm observed (reading j)] at triangle
  omega

/-- On equal bits the common reference returns that bit. On unequal bits
it returns false, assigning half the differences to each candidate. -/
def commonReference (sample : Sample) : Bool :=
  reading 0 sample && reading 1 sample

theorem common_has_32_errors :
    hamming (reading 0) commonReference = 32 ∧ hamming (reading 1) commonReference = 32 := by
  change hamming (fun sample : Sample => sample.1 0)
      (fun sample : Sample => sample.1 0 && sample.1 1) = 32 ∧
    hamming (fun sample : Sample => sample.1 1)
      (fun sample : Sample => sample.1 0 && sample.1 1) = 32
  rw [hamming_repeated (fun history => history 0) (fun history => history 0 && history 1),
    hamming_repeated (fun history => history 1) (fun history => history 0 && history 1)]
  decide

/-- Abstention is allowed, but a decoder cannot always give a unique correct
delay when the budget reaches 32 errors. -/
theorem no_uniform_32_error_decoder (decode : (Sample → Bool) → Option (Fin 3)) :
    ¬ ∀ delay observed, hamming (reading delay) observed ≤ 32 →
      decode observed = some delay := by
  intro guarantee
  have first := guarantee 0 commonReference common_has_32_errors.1.le
  have second := guarantee 1 commonReference common_has_32_errors.2.le
  have impossible : (0 : Fin 3) = 1 := Option.some.inj (first.symm.trans second)
  exact (by decide : (0 : Fin 3) ≠ 1) impossible

def observedWithErasures (delay : Fin 3) (sample : Sample) : Option Bool :=
  if reading 0 sample = reading 1 sample then some (reading delay sample) else none

theorem erased_views_equal : observedWithErasures 0 = observedWithErasures 1 := by
  funext sample
  by_cases same : reading 0 sample = reading 1 sample <;> simp [observedWithErasures, same]

theorem exactly_64_erasures :
    (∑ sample : Sample, if observedWithErasures 0 sample = none then 1 else 0) = 64 := by
  calc
    _ = hamming (reading 0) (reading 1) := by
      unfold hamming
      apply Finset.sum_congr rfl
      intro sample _
      by_cases same : reading 0 sample = reading 1 sample <;> simp [observedWithErasures, same]
    _ = _ := distinct_delays_distance (by decide)

end Research.LocalDynamics.DelayBoundary
