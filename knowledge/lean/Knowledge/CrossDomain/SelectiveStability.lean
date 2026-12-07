import Knowledge.Mathematics.SpectralToy

/-!
# Distinguish common-mode suppression from memory erasure

Sources / inspiration: MATHLIB, BALANCEDMEM, NERVA-HORIZON.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.CrossDomain.SelectiveStability

open Knowledge.Mathematics.SpectralToy
theorem stable_common_preserves_difference (x : ℝ × ℝ) : (step (1/2) (-1/2) x).1+(step (1/2) (-1/2) x).2 = 0 ∧ (step (1/2) (-1/2) x).1-(step (1/2) (-1/2) x).2 = x.1-x.2 := by
  constructor
  · apply common_mode_erased; norm_num
  · apply differential_preserved; norm_num
theorem nonzero_memory_survives (x : ℝ × ℝ) (h : x.1 ≠ x.2) : (step (1/2) (-1/2) x).1 ≠ (step (1/2) (-1/2) x).2 := by
  intro he; have hr := (stable_common_preserves_difference x).2; rw [he,sub_self] at hr; exact h (by linarith)
def SelectiveStabilizationTarget (suppress preserve : ℝ → ℝ) : Prop := (∀ x, |suppress x| ≤ |x|/2) ∧ ∀ x, preserve x = x

end Knowledge.CrossDomain.SelectiveStability
