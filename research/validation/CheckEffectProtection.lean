import Research.ActionChoice.EffectProtection

open Research.ActionChoice.EffectProtection

example : missDeltas 0 750_000 0.20 3 [100_000, 194_000, 288_000, 382_000] = [0, 0, 0, 0.20] := by
  norm_num [missDeltas]

example : missDeltas 0 750_000 0.20 3 [749_999, 750_000] = [0, 0.20] := by
  norm_num [missDeltas]

example : shiftedWeight 0.02 1.10 1.10 [-0.40] < 0.72 ∧
    ¬ shiftedWeight 0.02 1.10 1.10 [-0.20] < 0.72 ∧
    shiftedWeight 0.02 1.10 1.10 [-0.20, -0.20] < 0.72 := by
  have initial : (1.10 : ℝ) ∈ Set.Icc 0.02 1.10 := by norm_num
  have strong := below_after_effects initial (by norm_num : (0 : ℝ) ≤ 0.40)
    (by norm_num : (0.02 : ℝ) < 0.72) 1
  have single := below_after_effects initial (by norm_num : (0 : ℝ) ≤ 0.20)
    (by norm_num : (0.02 : ℝ) < 0.72) 1
  have double := below_after_effects initial (by norm_num : (0 : ℝ) ≤ 0.20)
    (by norm_num : (0.02 : ℝ) < 0.72) 2
  exact ⟨strong.mpr (by norm_num), fun h => by have h' := single.mp h; norm_num at h',
    double.mpr (by norm_num)⟩

example : 0.72 ≤ shiftedWeight 0.02 1.10 0.02
    (missDeltas 0 750_000 0.20 3
      ([100_000, 194_000, 288_000] ++ [382_000, 476_000, 570_000, 664_000])) := by
  apply above_after_misses <;> norm_num

private def actualEffect (context : Bool) : Bool := context
private def deliveredHistory (_ : Bool) : List Bool := [true, false, true]

example (read : List Bool → ℝ) : actualEffect true ≠ actualEffect false ∧
    ¬ (read (deliveredHistory true) < 0.72 ∧ 0.72 ≤ read (deliveredHistory false)) :=
  ⟨by decide, aliased_no_selective_brake deliveredHistory read rfl 0.72⟩
