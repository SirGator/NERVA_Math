import Research.Generalization

/-! LR-0071. Checks with a full-width 10⁻⁶ interval around each printed
agreement in the replicated Debian probe. The evidence itself is
verified by the separate native and keyboard replay. -/
open Research.Generalization

example {wrong zoom : ℝ} (w : |wrong - 0.994147| ≤ 0.000001)
    (z : |zoom - 0.986731| ≤ 0.000001) :
    ¬ ∃ t, wrong < t ∧ t ≤ zoom := by
  apply EffectCompetition.crossed_intervals
  · linarith [(abs_le.mp w).1]
  · linarith [(abs_le.mp z).2]

example {a b : ℝ} (ha : 0 < a) :
    ¬ (0.995 ≤ RepresentationFormation.axisDrive a b ∧
       0.995 ≤ RepresentationFormation.axisDrive b a) := by
  rintro ⟨u, v⟩
  have h := RepresentationFormation.simultaneous_threshold_bound ha (by norm_num) u v
  norm_num at h

example : ¬ MemoryConsolidation.Safe (1 : ℝ) [0.2, 0.3, 0.5] := by
  rw [MemoryConsolidation.safe_iff]
  norm_num

example : EffectCompetition.accept 0.995 1 0.997 ∧
    ¬ EffectCompetition.accept 0.995 0.997 1 := by
  rw [EffectCompetition.reciprocal_iff (by norm_num)]
  norm_num
