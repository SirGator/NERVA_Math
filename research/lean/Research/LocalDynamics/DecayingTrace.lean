module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.DecayingTrace

/-- Round a quarter to the nearest integer, with exact halves away from zero. -/
def roundQuarter (numerator : ℤ) : ℤ :=
  if 0 ≤ numerator then (numerator + 2) / 4 else -((-numerator + 2) / 4)

theorem roundQuarter_abs_error (numerator : ℤ) :
    |4 * roundQuarter numerator - numerator| ≤ 2 := by
  rw [abs_le]
  unfold roundQuarter
  split_ifs <;> constructor <;> omega

theorem roundQuarter_half_away (numerator : ℤ) (half : numerator % 4 = 2) :
    4 * roundQuarter numerator - numerator = (if 0 ≤ numerator then 2 else -2) := by
  unfold roundQuarter
  split_ifs <;> omega

theorem roundQuarter_neg (numerator : ℤ) :
    roundQuarter (-numerator) = -roundQuarter numerator := by
  unfold roundQuarter
  split_ifs <;> omega

/-- The stored trace uses the symmetric range from -127 to 127. -/
def update (cue previous : ℤ) : ℤ :=
  roundQuarter (3 * 127 * cue + previous)

theorem update_bounds {cue previous : ℤ} (hc : cue = -1 ∨ cue = 1)
    (hp : previous ∈ Set.Icc (-127 : ℤ) 127) :
    update cue previous ∈ Set.Icc (-127 : ℤ) 127 := by
  obtain ⟨hl, hh⟩ := hp
  rcases hc with rfl | rfl <;> unfold update roundQuarter <;>
    split_ifs <;> constructor <;> omega

theorem update_neg (cue previous : ℤ) :
    update (-cue) (-previous) = -update cue previous := by
  unfold update
  rw [show 3 * 127 * -cue + -previous = -(3 * 127 * cue + previous) by ring, roundQuarter_neg]

noncomputable def normalized (stored : ℤ) : ℝ :=
  (stored : ℝ) / 127

theorem normalized_bounds {stored : ℤ} (h : stored ∈ Set.Icc (-127 : ℤ) 127) :
    |normalized stored| ≤ 1 := by
  have hl : (-127 : ℝ) ≤ (stored : ℝ) := by exact_mod_cast h.1
  have hh : (stored : ℝ) ≤ 127 := by exact_mod_cast h.2
  rw [abs_le]
  unfold normalized
  exact ⟨by linarith only [hl], by linarith only [hh]⟩

noncomputable def roundingError (cue previous : ℤ) : ℝ :=
  normalized (update cue previous) - (3 * (cue : ℝ) / 4 + normalized previous / 4)

theorem update_rounding_error (cue previous : ℤ) :
    |roundingError cue previous| ≤ 1 / 254 := by
  obtain ⟨hl, hh⟩ := abs_le.mp (roundQuarter_abs_error (3 * 127 * cue + previous))
  have hl' : (-2 : ℝ) ≤ 4 * (update cue previous : ℝ) - (3 * 127 * (cue : ℝ) + previous) := by
    exact_mod_cast hl
  have hh' : 4 * (update cue previous : ℝ) - (3 * 127 * (cue : ℝ) + previous) ≤ 2 := by
    exact_mod_cast hh
  rw [abs_le]
  unfold roundingError normalized
  exact ⟨by linarith only [hl'], by linarith only [hh']⟩

noncomputable def traceStep (cue previous error : ℝ) : ℝ :=
  3 * cue / 4 + previous / 4 + error

theorem realizes_step (cue previous : ℤ) :
    traceStep cue (normalized previous) (roundingError cue previous) =
      normalized (update cue previous) := by
  unfold traceStep roundingError
  ring

/-- The first cue and first error are the most recent. -/
theorem three_steps (x₁ x₂ x₃ previous e₁ e₂ e₃ : ℝ) :
    traceStep x₁ (traceStep x₂ (traceStep x₃ previous e₃) e₂) e₁ -
      (3 / 4 * x₁ + 3 / 16 * x₂ + 3 / 64 * x₃) =
      previous / 64 + e₁ + e₂ / 4 + e₃ / 16 := by
  unfold traceStep
  ring

theorem three_step_error {x₁ x₂ x₃ previous e₁ e₂ e₃ : ℝ}
    (hp : |previous| ≤ 1)
    (h₁ : |e₁| ≤ 1 / 254) (h₂ : |e₂| ≤ 1 / 254) (h₃ : |e₃| ≤ 1 / 254) :
    |traceStep x₁ (traceStep x₂ (traceStep x₃ previous e₃) e₂) e₁ -
      (3 / 4 * x₁ + 3 / 16 * x₂ + 3 / 64 * x₃)| ≤ 169 / 8128 := by
  obtain ⟨hpl, hph⟩ := abs_le.mp hp
  obtain ⟨h₁l, h₁h⟩ := abs_le.mp h₁
  obtain ⟨h₂l, h₂h⟩ := abs_le.mp h₂
  obtain ⟨h₃l, h₃h⟩ := abs_le.mp h₃
  rw [three_steps, abs_le]
  exact ⟨by linarith only [hpl, h₁l, h₂l, h₃l], by linarith only [hph, h₁h, h₂h, h₃h]⟩

/-- The error bound applies to the actual rounded integer recurrence. -/
theorem rounded_three_step_error {cue₁ cue₂ cue₃ previous : ℤ}
    (hp : previous ∈ Set.Icc (-127 : ℤ) 127) :
    |normalized (update cue₁ (update cue₂ (update cue₃ previous))) -
      (3 / 4 * (cue₁ : ℝ) + 3 / 16 * (cue₂ : ℝ) + 3 / 64 * (cue₃ : ℝ))| ≤ 169 / 8128 := by
  simpa only [realizes_step] using
    three_step_error (x₁ := cue₁) (x₂ := cue₂) (x₃ := cue₃) (normalized_bounds hp)
      (update_rounding_error cue₁ (update cue₂ (update cue₃ previous)))
      (update_rounding_error cue₂ (update cue₃ previous))
      (update_rounding_error cue₃ previous)

end Research.LocalDynamics.DecayingTrace
