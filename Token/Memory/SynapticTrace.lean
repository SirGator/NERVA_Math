import Mathlib

namespace NERVA.Token

/-- Real-arithmetic form of one bounded transient edge update. -/
noncomputable def synapticTraceStep (retention trace write pre post polarity : ℝ) : ℝ :=
  max (-(9 / 10)) (min (9 / 10)
    (retention * trace + write * (9 / 40 * polarity * pre * post)))

theorem synapticTraceStep_bounds (r s g pre post p : ℝ) :
    synapticTraceStep r s g pre post p ∈ Set.Icc (-(9 / 10)) (9 / 10) := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem synapticTraceStep_closed (r s pre post p : ℝ)
    (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc (-(9 / 10)) (9 / 10)) :
    synapticTraceStep r s 0 pre post p = r * s := by
  obtain ⟨hr₀, hr₁⟩ := hr
  obtain ⟨hs₀, hs₁⟩ := hs
  have hlo := mul_le_mul_of_nonneg_left hs₀ hr₀
  have hhi := mul_le_mul_of_nonneg_left hs₁ hr₀
  unfold synapticTraceStep
  rw [zero_mul, add_zero, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem synapticTrace_gain_bounds (s : ℝ) (hs : s ∈ Set.Icc (-(9 / 10)) (9 / 10)) :
    1 + s ∈ Set.Icc (1 / 10) (19 / 10) := by
  obtain ⟨lo, hi⟩ := hs
  constructor <;> linarith

end NERVA.Token
