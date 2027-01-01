module

public import Mathlib

@[expose] public section

/-! E-28 bounds a finite cross-moment and separates the four candidate
moment intervals for an additive trace. -/
namespace Research.LocalDynamics.TraceMoment

open scoped BigOperators

noncomputable def mean {ι : Type*} (batch : Finset ι) (value : ι → ℝ) : ℝ :=
  (∑ i ∈ batch, value i) / (batch.card : ℝ)

noncomputable def crossMoment {ι : Type*} (batch : Finset ι) (y x : ι → ℝ) : ℝ :=
  mean batch (fun i => y i * x i)

noncomputable def traceValue (x₁ x₂ x₃ : ℝ) : ℝ :=
  (3 / 4) * x₁ + (3 / 16) * x₂ + (3 / 64) * x₃

noncomputable def radius : ℝ := 169 / 8128

private theorem abs_mean_le {ι : Type*} {batch : Finset ι} (hb : batch.Nonempty)
    {value : ι → ℝ} {bound : ℝ} (pointwise : ∀ i ∈ batch, |value i| ≤ bound) :
    |mean batch value| ≤ bound := by
  have countPos : 0 < (batch.card : ℝ) := by exact_mod_cast hb.card_pos
  rw [mean, abs_div, abs_of_pos countPos, div_le_iff₀ countPos]
  calc
    _ ≤ ∑ i ∈ batch, |value i| := Finset.abs_sum_le_sum_abs value batch
    _ ≤ ∑ _i ∈ batch, bound := Finset.sum_le_sum pointwise
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem mean_trace_error {ι : Type*} (batch : Finset ι)
    (y h x₁ x₂ x₃ : ι → ℝ) :
    crossMoment batch y h -
      traceValue (crossMoment batch y x₁) (crossMoment batch y x₂) (crossMoment batch y x₃) =
      mean batch (fun i => y i * (h i - traceValue (x₁ i) (x₂ i) (x₃ i))) := by
  have expand : (fun i => y i * (h i - traceValue (x₁ i) (x₂ i) (x₃ i))) =
      fun i => y i * h i - ((3 / 4) * (y i * x₁ i) +
        (3 / 16) * (y i * x₂ i) + (3 / 64) * (y i * x₃ i)) := by
    funext i
    unfold traceValue
    ring
  rw [expand]
  unfold crossMoment mean traceValue
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Multiplication by a probe bounded by one and averaging preserve the
pointwise error bound. -/
theorem cross_moment_error_bound {ι : Type*} {batch : Finset ι} (hb : batch.Nonempty)
    {y h x₁ x₂ x₃ : ι → ℝ} {bound : ℝ}
    (hy : ∀ i ∈ batch, |y i| ≤ 1)
    (hh : ∀ i ∈ batch, |h i - traceValue (x₁ i) (x₂ i) (x₃ i)| ≤ bound) :
    |crossMoment batch y h -
      traceValue (crossMoment batch y x₁) (crossMoment batch y x₂) (crossMoment batch y x₃)| ≤
        bound := by
  rw [mean_trace_error]
  apply abs_mean_le hb
  intro i hi
  rw [abs_mul]
  calc
    _ ≤ 1 * |h i - traceValue (x₁ i) (x₂ i) (x₃ i)| :=
      mul_le_mul_of_nonneg_right (hy i hi) (abs_nonneg _)
    _ ≤ bound := by simpa using hh i hi

/-- Candidate zero means no matching source. Candidates one through three
represent the three possible matching lags in ascending lag order. -/
noncomputable def center : Fin 4 → ℝ :=
  ![0, 3 / 4, 3 / 16, 3 / 64]

noncomputable def expectedMoment (candidate : Fin 4) (lag : Fin 3) : ℝ :=
  if candidate.val = lag.val + 1 then 1 else 0

theorem one_hot_center (candidate : Fin 4) :
    traceValue (expectedMoment candidate 0) (expectedMoment candidate 1)
      (expectedMoment candidate 2) = center candidate := by
  fin_cases candidate <;> norm_num [traceValue, expectedMoment, center]

noncomputable def enclosure (candidate : Fin 4) : Set ℝ :=
  Set.Icc (center candidate - radius) (center candidate + radius)

theorem one_hot_cross_moment_mem {ι : Type*} {batch : Finset ι} (hb : batch.Nonempty)
    {y h x₁ x₂ x₃ : ι → ℝ} (candidate : Fin 4)
    (hy : ∀ i ∈ batch, |y i| ≤ 1)
    (hh : ∀ i ∈ batch, |h i - traceValue (x₁ i) (x₂ i) (x₃ i)| ≤ radius)
    (hx₁ : crossMoment batch y x₁ = expectedMoment candidate 0)
    (hx₂ : crossMoment batch y x₂ = expectedMoment candidate 1)
    (hx₃ : crossMoment batch y x₃ = expectedMoment candidate 2) :
    crossMoment batch y h ∈ enclosure candidate := by
  have hbound := cross_moment_error_bound hb hy hh
  rw [hx₁, hx₂, hx₃, one_hot_center] at hbound
  obtain ⟨lower, upper⟩ := abs_le.mp hbound
  exact ⟨by linarith only [lower], by linarith only [upper]⟩

theorem distinct_centers_separated {i j : Fin 4} (distinct : i ≠ j) :
    2 * radius < |center i - center j| := by
  fin_cases i <;> fin_cases j <;> norm_num [center, radius] at *

theorem enclosures_pairwise_disjoint :
    Pairwise (fun i j => Disjoint (enclosure i) (enclosure j)) := by
  intro i j distinct
  rw [Set.disjoint_left]
  intro value hi hj
  have hiBound : |center i - value| ≤ radius := by
    exact abs_le.mpr ⟨by linarith only [hi.2], by linarith only [hi.1]⟩
  have hjBound : |value - center j| ≤ radius := by
    exact abs_le.mpr ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  apply (not_le_of_gt (distinct_centers_separated distinct))
  calc
    |center i - center j| = |(center i - value) + (value - center j)| := by
      congr 1
      ring
    _ ≤ |center i - value| + |value - center j| := abs_add_le _ _
    _ ≤ 2 * radius := by linarith only [hiBound, hjBound]

theorem unique_enclosure {value : ℝ} {candidate : Fin 4} (inside : value ∈ enclosure candidate) :
    ∃! index, value ∈ enclosure index := by
  refine ⟨candidate, inside, ?_⟩
  intro index hi
  by_contra distinct
  exact Set.disjoint_left.mp (enclosures_pairwise_disjoint distinct) hi inside

/-- Three binary values form eight possible histories. -/
abbrev ThreeBitHistory := Fin 3 → Bool

theorem three_bit_history_count : Fintype.card ThreeBitHistory = 8 := by decide

/-- Exact reconstruction of every possible history requires distinct
states for all histories. This imposes no claim about statistical estimates. -/
theorem exact_reconstruction_requires_eight_states {State : Type*} [Fintype State]
    (encode : ThreeBitHistory → State) (decode : State → ThreeBitHistory)
    (recover : Function.LeftInverse decode encode) :
    8 ≤ Fintype.card State := by
  simpa only [three_bit_history_count] using
    Fintype.card_le_of_injective encode recover.injective

/-- Keeping the three bits as the state attains the eight-state bound. -/
theorem three_bit_capacity_attained :
    Fintype.card ThreeBitHistory = 8 ∧
      Function.LeftInverse (id : ThreeBitHistory → ThreeBitHistory) id :=
  ⟨three_bit_history_count, fun _ => rfl⟩

/-- Shifting modulo eight drops the oldest contribution and stores the
two retained bits alongside the current input. -/
theorem three_bit_register_update {old x₃ x₂ x₁ now : ℕ}
    (hold : old = 4 * x₃ + 2 * x₂ + x₁)
    (hx₂ : x₂ ≤ 1) (hx₁ : x₁ ≤ 1) (hnow : now ≤ 1) :
    (2 * old + now) % 8 = 4 * x₂ + 2 * x₁ + now := by
  omega

/-- A delay candidate survives successive conjunctions exactly when it was
initially possible and every recorded comparison matched. -/
theorem conjunction_survives_iff (initial : Bool) (comparisons : List Bool) :
    comparisons.foldl (· && ·) initial = true ↔
      initial = true ∧ ∀ agreement ∈ comparisons, agreement = true := by
  induction comparisons generalizing initial with
  | nil => simp
  | cons agreement rest ih => simp [ih, and_assoc]

end Research.LocalDynamics.TraceMoment
