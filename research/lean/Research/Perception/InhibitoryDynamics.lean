module

public import Mathlib

@[expose] public section

/-! LR-0073. Cell-local relay sensitivity. The trace and voltage precede the batch. -/
namespace Research.Perception.InhibitoryDynamics

noncomputable def gain (w v t : ℝ) := (1 + w * (13/20) * v) / (1 + w * (8/5) * t)

variable {w v t : ℝ}

theorem amplifies_iff (hw : 0 < w) (ht : 0 ≤ t) :
    1 < gain w v t ↔ 32*t < 13*v := by
  unfold gain
  rw [lt_div_iff₀ (by positivity), one_mul]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ hw.le
    linarith
  · intro h
    linarith [mul_lt_mul_of_pos_left h hw]

theorem gain_bounds (hw : w ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) : 0 < gain w v t ∧ gain w v t ≤ 33/20 := by
  obtain ⟨wa, wb⟩ := hw
  obtain ⟨va, vb⟩ := hv
  unfold gain
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul wb vb va zero_le_one, mul_nonneg wa ht]

theorem trace_suppresses (hw : 0 < w) (hv : 0 ≤ v) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : gain w v b < gain w v a := by
  unfold gain
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (by linarith [mul_lt_mul_of_pos_left hab hw])

theorem quiescent (w : ℝ) : gain w 0 0 = 1 := by simp [gain]

end Research.Perception.InhibitoryDynamics
