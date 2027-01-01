module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.TraceReadback

private theorem unit_bounds {x : ℝ} (hx : x = -1 ∨ x = 1) : -1 ≤ x ∧ x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

private theorem sign_of_near_bit {h x : ℝ} (hx : x = -1 ∨ x = 1)
    (close : |h - 3 / 4 * x| < 3 / 4) : Real.sign h = x := by
  obtain ⟨lo, hi⟩ := abs_lt.mp close
  rcases hx with rfl | rfl
  · exact Real.sign_of_neg (by linarith only [hi])
  · exact Real.sign_of_pos (by linarith only [lo])

/-- Successively reading the sign and subtracting the decoded bit recovers
the last three cue bits even with the stated total error in the trace. -/
theorem readback_three {h x₁ x₂ x₃ : ℝ}
    (hx₁ : x₁ = -1 ∨ x₁ = 1) (hx₂ : x₂ = -1 ∨ x₂ = 1) (hx₃ : x₃ = -1 ∨ x₃ = 1)
    (close : |h - (3 / 4 * x₁ + 3 / 16 * x₂ + 3 / 64 * x₃)| ≤ 169 / 8128) :
    let first := Real.sign h
    let remainder := 4 * h - 3 * first
    let second := Real.sign remainder
    let third := Real.sign (4 * remainder - 3 * second)
    first = x₁ ∧ second = x₂ ∧ third = x₃ := by
  obtain ⟨lo, hi⟩ := abs_le.mp close
  obtain ⟨lo₂, hi₂⟩ := unit_bounds hx₂
  obtain ⟨lo₃, hi₃⟩ := unit_bounds hx₃
  have first : Real.sign h = x₁ := by
    apply sign_of_near_bit hx₁
    exact abs_lt.mpr ⟨by linarith only [lo, lo₂, lo₃], by linarith only [hi, hi₂, hi₃]⟩
  have second : Real.sign (4 * h - 3 * x₁) = x₂ := by
    apply sign_of_near_bit hx₂
    exact abs_lt.mpr ⟨by linarith only [lo, lo₃], by linarith only [hi, hi₃]⟩
  have third : Real.sign (4 * (4 * h - 3 * x₁) - 3 * x₂) = x₃ := by
    apply sign_of_near_bit hx₃
    exact abs_lt.mpr ⟨by linarith only [lo], by linarith only [hi]⟩
  dsimp only
  rw [first, second, third]
  exact ⟨rfl, rfl, rfl⟩

/-- Pooling one lag-one panel and four lag-three panels yields the lag-two
center even though no panel has lag two. -/
theorem mixed_lag_center : ((3 / 4 : ℝ) + 4 * (3 / 64)) / 5 = 3 / 16 := by
  norm_num

theorem mixed_lag_in_middle_band {first third radius : ℝ}
    (hfirst : |first - 3 / 4| ≤ radius) (hthird : |third - 3 / 64| ≤ radius) :
    |(first + 4 * third) / 5 - 3 / 16| ≤ radius := by
  obtain ⟨loFirst, hiFirst⟩ := abs_le.mp hfirst
  obtain ⟨loThird, hiThird⟩ := abs_le.mp hthird
  exact abs_le.mpr ⟨by linarith only [loFirst, loThird],
    by linarith only [hiFirst, hiThird]⟩

end Research.LocalDynamics.TraceReadback
