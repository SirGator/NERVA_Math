import Token.Memory.DeltaRead

open NERVA.Token

/-- Conservative constants covering the learned retentions and fp32 mix
of the projected Delta prose fit, interpreted in the real model. -/
example (mix retention : ℝ) (mixUpper : mix ≤ 0.150001)
    (retentionNonnegative : 0 ≤ retention) (retentionUpper : retention ≤ 0.915) :
    mix * retention ^ 16 < 0.0363 := by
  calc
    _ ≤ (0.150001 : ℝ) * (0.915 : ℝ) ^ 16 :=
      mul_le_mul mixUpper (pow_le_pow_left₀ retentionNonnegative retentionUpper _)
        (pow_nonneg retentionNonnegative _) (by norm_num)
    _ < _ := by norm_num

example (mix retention : ℝ) (mixUpper : mix ≤ 0.150001)
    (retentionNonnegative : 0 ≤ retention) (retentionUpper : retention ≤ 0.915) :
    mix * retention ^ 48 < 0.00212 := by
  calc
    _ ≤ (0.150001 : ℝ) * (0.915 : ℝ) ^ 48 :=
      mul_le_mul mixUpper (pow_le_pow_left₀ retentionNonnegative retentionUpper _)
        (pow_nonneg retentionNonnegative _) (by norm_num)
    _ < _ := by norm_num

/-- The factor 0.915 is independent of the number of written values. -/
example (writes : List (ℝ × (Fin 21 → ℝ))) (left right query : Fin 21 → ℝ)
    (unit : associationRead query query ≤ 1) :
    let step := fun row (write : ℝ × (Fin 21 → ℝ)) =>
      associationDeltaWrite 0.915 write.1 row write.2
    (associationRead (writes.foldl step left) query -
        associationRead (writes.foldl step right) query) ^ 2 ≤
      ((0.915 : ℝ) ^ 2) ^ writes.length * associationDistanceSq left right :=
  associationDeltaRead_unit_query_bound 0.915 writes left right query unit

example : Fintype.card (Fin ((327 + 16 - 1) / 16) × Fin 327) = 6867 := by
  norm_num [Fintype.card_prod]

/-- A fully open write can overwrite an aligned unit-key read at retention one. -/
example {n : ℕ} (value : ℝ) (row key : Fin n → ℝ)
    (unit : associationRead key key = 1) :
    associationRead
      (gatedDeltaWriteWithDivisor 1 1 value (max 1 (associationRead key key)) row key)
      key = value := by
  simpa using gatedNormalizedDeltaRead_unit_retention_aligned 1 value row key unit
