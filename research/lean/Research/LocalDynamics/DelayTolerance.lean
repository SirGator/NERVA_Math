module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.DelayTolerance

variable {Candidate : Type*}

structure Measurement (Candidate : Type*) where
  prediction : Candidate → Bool
  sensor : Option Bool

def missingAt (measurement : Measurement Candidate) : ℕ :=
  match measurement.sensor with
  | none => 1
  | some _ => 0

def differenceAt (first second : Candidate) (measurement : Measurement Candidate) : ℕ :=
  if measurement.prediction first = measurement.prediction second then 0 else 1

def observedDifferenceAt (first second : Candidate) (measurement : Measurement Candidate) : ℕ :=
  match measurement.sensor with
  | none => 0
  | some _ => differenceAt first second measurement

def lossAt (candidate : Candidate) (measurement : Measurement Candidate) : ℕ :=
  match measurement.sensor with
  | none => 0
  | some value => if measurement.prediction candidate = value then 0 else 1

def missing (series : List (Measurement Candidate)) : ℕ :=
  (series.map missingAt).sum

def difference (series : List (Measurement Candidate)) (first second : Candidate) : ℕ :=
  (series.map (differenceAt first second)).sum

def observedDifference (series : List (Measurement Candidate)) (first second : Candidate) : ℕ :=
  (series.map (observedDifferenceAt first second)).sum

def loss (series : List (Measurement Candidate)) (candidate : Candidate) : ℕ :=
  (series.map (lossAt candidate)).sum

private theorem differenceAt_le_observed_add_missing (measurement : Measurement Candidate)
    (first second : Candidate) :
    differenceAt first second measurement ≤
      observedDifferenceAt first second measurement + missingAt measurement := by
  cases hs : measurement.sensor with
  | none =>
      by_cases h : measurement.prediction first = measurement.prediction second <;>
        simp [differenceAt, observedDifferenceAt, missingAt, hs, h]
  | some value => simp [observedDifferenceAt, missingAt, hs]

private theorem observedDifferenceAt_le_losses (measurement : Measurement Candidate)
    (first second : Candidate) :
    observedDifferenceAt first second measurement ≤
      lossAt first measurement + lossAt second measurement := by
  cases hs : measurement.sensor with
  | none => simp [observedDifferenceAt, lossAt, hs]
  | some value =>
      cases hi : measurement.prediction first <;> cases hj : measurement.prediction second <;>
        cases value <;> simp [observedDifferenceAt, differenceAt, lossAt, hs, hi, hj]

/-- At most one disagreement per missing observation can be concealed. -/
theorem difference_le_observed_add_missing (series : List (Measurement Candidate))
    (first second : Candidate) :
    difference series first second ≤ observedDifference series first second + missing series := by
  induction series with
  | nil => simp [difference, observedDifference, missing]
  | cons measurement remaining ih =>
      have h := differenceAt_le_observed_add_missing measurement first second
      simp only [difference, observedDifference, missing, List.map_cons, List.sum_cons] at *
      omega

/-- On every observed disagreement, at least one of the two decoders errs. -/
theorem observed_difference_le_losses (series : List (Measurement Candidate))
    (first second : Candidate) :
    observedDifference series first second ≤ loss series first + loss series second := by
  induction series with
  | nil => simp [observedDifference, loss]
  | cons measurement remaining ih =>
      have h := observedDifferenceAt_le_losses measurement first second
      simp only [observedDifference, loss, List.map_cons, List.sum_cons] at *
      omega

def Certified (series : List (Measurement Candidate)) (candidate : Candidate) : Prop :=
  ∀ other, other ≠ candidate → 2 * loss series candidate < observedDifference series candidate other

theorem certified_strict_minimizer {series : List (Measurement Candidate)}
    {candidate other : Candidate} (certificate : Certified series candidate)
    (different : other ≠ candidate) :
    loss series candidate < loss series other := by
  have hc := certificate other different
  have hd := observed_difference_le_losses series candidate other
  omega

theorem certified_unique {series : List (Measurement Candidate)} {first second : Candidate}
    (hfirst : Certified series first) (hsecond : Certified series second) :
    first = second := by
  by_contra h
  exact (not_lt_of_ge (certified_strict_minimizer hsecond h).le)
    (certified_strict_minimizer hfirst (Ne.symm h))

/-- The full prediction distance can certify the result despite errors and
erasures, without counting an erasure as a negative observation. -/
theorem certify_of_error_and_missing_budget {series : List (Measurement Candidate)}
    {correct : Candidate}
    (budget : ∀ other, other ≠ correct →
      2 * loss series correct + missing series < difference series correct other) :
    Certified series correct := by
  intro other different
  have hb := budget other different
  have hd := difference_le_observed_add_missing series correct other
  omega

theorem certify_at_most_31_errors_one_missing {series : List (Measurement Candidate)}
    {correct : Candidate} (he : loss series correct ≤ 31) (hm : missing series ≤ 1)
    (separated : ∀ other, other ≠ correct → 64 ≤ difference series correct other) :
    Certified series correct := by
  apply certify_of_error_and_missing_budget
  intro other different
  have hs := separated other different
  omega

def predictedClassAt (candidate : Candidate) (value : Bool)
    (measurement : Measurement Candidate) : ℕ :=
  if measurement.prediction candidate = value then 1 else 0

def observedClassAt (value : Bool) (measurement : Measurement Candidate) : ℕ :=
  if measurement.sensor = some value then 1 else 0

def predictedClassCount (series : List (Measurement Candidate))
    (candidate : Candidate) (value : Bool) : ℕ :=
  (series.map (predictedClassAt candidate value)).sum

def observedClassCount (series : List (Measurement Candidate)) (value : Bool) : ℕ :=
  (series.map (observedClassAt value)).sum

private theorem predictedClassAt_le_observed_add_loss_missing
    (measurement : Measurement Candidate) (candidate : Candidate) (value : Bool) :
    predictedClassAt candidate value measurement ≤
      observedClassAt value measurement + lossAt candidate measurement + missingAt measurement := by
  cases hs : measurement.sensor with
  | none =>
      by_cases hp : measurement.prediction candidate = value <;>
        simp [predictedClassAt, observedClassAt, lossAt, missingAt, hs, hp]
  | some observed =>
      cases hp : measurement.prediction candidate <;> cases observed <;> cases value <;>
        simp [predictedClassAt, observedClassAt, lossAt, missingAt, hs, hp]

/-- Every predicted occurrence is observed in the same class, lost to a
prediction error, or concealed by a missing measurement. -/
theorem predicted_class_le_observed_add_loss_missing (series : List (Measurement Candidate))
    (candidate : Candidate) (value : Bool) :
    predictedClassCount series candidate value ≤
      observedClassCount series value + loss series candidate + missing series := by
  induction series with
  | nil => simp [predictedClassCount, observedClassCount, loss, missing]
  | cons measurement remaining ih =>
      have h := predictedClassAt_le_observed_add_loss_missing measurement candidate value
      simp only [predictedClassCount, observedClassCount, loss, missing, List.map_cons,
        List.sum_cons] at *
      omega

theorem observed_class_count_pos_iff (series : List (Measurement Candidate)) (value : Bool) :
    0 < observedClassCount series value ↔ ∃ measurement ∈ series, measurement.sensor = some value := by
  induction series with
  | nil => simp [observedClassCount]
  | cons head tail ih =>
      have hcount : observedClassCount (head :: tail) value =
          observedClassAt value head + observedClassCount tail value := rfl
      rw [hcount, observedClassAt]
      by_cases hh : head.sensor = some value
      · rw [ite_eq_left hh]
        exact ⟨fun _ => ⟨head, List.mem_cons_self, hh⟩, fun _ => by omega⟩
      · rw [ite_eq_right hh, zero_add, ih]
        constructor
        · rintro ⟨measurement, hmem, hclass⟩
          exact ⟨measurement, List.mem_cons_of_mem _ hmem, hclass⟩
        · rintro ⟨measurement, hmem, hclass⟩
          rcases List.mem_cons.mp hmem with heq | htail
          · subst measurement
            exact False.elim (hh hclass)
          · exact ⟨measurement, htail, hclass⟩

theorem observed_class_present_of_loss_and_missing_budget
    {series : List (Measurement Candidate)} {candidate : Candidate} {value : Bool}
    (h : loss series candidate + missing series < predictedClassCount series candidate value) :
    ∃ measurement ∈ series, measurement.sensor = some value := by
  apply (observed_class_count_pos_iff series value).mp
  have hb := predicted_class_le_observed_add_loss_missing series candidate value
  omega

/-- The two classes survive as actual observed values, since losing either
would require at least 64 prediction errors and missing measurements combined. -/
theorem both_classes_present_of_64 {series : List (Measurement Candidate)} {correct : Candidate}
    (support : ∀ value, 64 ≤ predictedClassCount series correct value)
    (budget : 2 * loss series correct + missing series < 64) :
    ∀ value, ∃ measurement ∈ series, measurement.sensor = some value := by
  intro value
  apply observed_class_present_of_loss_and_missing_budget (candidate := correct)
  have hs := support value
  omega

theorem certified_and_both_classes_of_64 {series : List (Measurement Candidate)} {correct : Candidate}
    (separated : ∀ other, other ≠ correct → 64 ≤ difference series correct other)
    (support : ∀ value, 64 ≤ predictedClassCount series correct value)
    (budget : 2 * loss series correct + missing series < 64) :
    Certified series correct ∧
      ∀ value, ∃ measurement ∈ series, measurement.sensor = some value := by
  refine ⟨certify_of_error_and_missing_budget (fun other different => ?_),
    both_classes_present_of_64 support budget⟩
  exact budget.trans_le (separated other different)

end Research.LocalDynamics.DelayTolerance
