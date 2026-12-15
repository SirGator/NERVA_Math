module

public import Mathlib
public import Research.Perception.InhibitoryDynamics

@[expose] public section

/-! LR-0074 · NSCRD. Comparison dynamics with identical external forcing and a uniform bound along the orbit. -/
namespace Research.Scaling.Feedback

theorem geometric (d : ℕ → ℝ) (q : ℝ) (positive : 0 ≤ q)
    (step : ∀ i, d (i+1) ≤ q * d i) (n : ℕ) : d n ≤ q^n * d 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (step n).trans (mul_le_mul_of_nonneg_left ih positive)

theorem decay (d : ℕ → ℝ) (q : ℝ) (hq : q ∈ Set.Ico (0:ℝ) 1)
    (nn : ∀ i, 0 ≤ d i) (step : ∀ i, d (i+1) ≤ q * d i) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const (d 0)
  rw [zero_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim nn
    (geometric d q hq.1 step)

theorem no_inversion (x y g : ℝ) (pos : 0 < g) : g*x < g*y ↔ x < y :=
  mul_lt_mul_iff_right₀ pos

theorem cut_effect (base w spike : ℝ) :
    base + w*spike ≠ base ↔ w ≠ 0 ∧ spike ≠ 0 := by simp

end Research.Scaling.Feedback
