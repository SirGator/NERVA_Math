module

public import Mathlib

@[expose] public section

/-! LR-0073. The slow contact moves first during rest. Both registers evolve. -/
namespace Research.Perception.MemoryConsolidationDynamics

noncomputable def slow (f s : ℝ) := s + (f-s)/8
noncomputable def fast (f s : ℝ) := f + (slow f s - f)/16

theorem rest_gap (f s : ℝ) :
    fast f s - slow f s = 105/128 * (f - s) := by
  unfold fast slow
  ring

theorem conserved (f s : ℝ) :
    16 * fast f s + 7 * slow f s = 16*f + 7*s := by
  unfold fast slow
  ring

noncomputable def sleep : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | n+1, p => let q := sleep n p
              (fast q.1 q.2, slow q.1 q.2)

theorem repeated_gap (n : ℕ) (p : ℝ × ℝ) :
    (sleep n p).1 - (sleep n p).2 = (105/128)^n * (p.1 - p.2) := by
  induction n with
  | zero => simp [sleep]
  | succ n ih =>
    simp only [sleep, rest_gap, ih, pow_succ]
    ring

/-- Consolidation can lower the strength actually presented to the cell. -/
theorem efficacy_decreases_iff (f s : ℝ) :
    (3 * fast f s + slow f s)/4 < (3*f+s)/4 ↔ s < f := by
  unfold fast slow
  constructor <;> intro h <;> linarith

end Research.Perception.MemoryConsolidationDynamics
