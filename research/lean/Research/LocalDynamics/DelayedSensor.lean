module

public import Research.LocalDynamics.ExternalValidation

@[expose] public section

namespace Research.LocalDynamics.DelayedSensor

open ExternalValidation (indicator)

/-- The reading combines the later source, earlier action and measurement error. -/
noncomputable def reading (source coupling error : ℝ) (action : Bool) : ℝ :=
  source + indicator action * coupling + error

/-- Subtract two trials with the same arbitrary source and forced action states. -/
noncomputable def calibrationDelta (source coupling errorOff errorOn : ℝ) : ℝ :=
  reading source coupling errorOn true - reading source coupling errorOff false

theorem calibration_contains {source coupling errorOff errorOn epsilon : ℝ}
    (hoff : |errorOff| ≤ epsilon) (hon : |errorOn| ≤ epsilon) :
    let delta := calibrationDelta source coupling errorOff errorOn
    coupling ∈ Set.Icc (delta - 2 * epsilon) (delta + 2 * epsilon) := by
  obtain ⟨hlOff, huOff⟩ := abs_le.mp hoff
  obtain ⟨hlOn, huOn⟩ := abs_le.mp hon
  dsimp only [calibrationDelta, reading, indicator]
  exact ⟨by linarith only [huOn, hlOff], by linarith only [hlOn, huOff]⟩

/-- Intersecting two valid calibration intervals keeps the true coupling. -/
theorem intersect_calibrations_contains
    {source₁ source₂ coupling errorOff₁ errorOn₁ errorOff₂ errorOn₂ epsilon : ℝ}
    (hoff₁ : |errorOff₁| ≤ epsilon) (hon₁ : |errorOn₁| ≤ epsilon)
    (hoff₂ : |errorOff₂| ≤ epsilon) (hon₂ : |errorOn₂| ≤ epsilon) :
    let delta₁ := calibrationDelta source₁ coupling errorOff₁ errorOn₁
    let delta₂ := calibrationDelta source₂ coupling errorOff₂ errorOn₂
    coupling ∈ Set.Icc (max (delta₁ - 2 * epsilon) (delta₂ - 2 * epsilon))
      (min (delta₁ + 2 * epsilon) (delta₂ + 2 * epsilon)) := by
  have h₁ := calibration_contains (source := source₁) (coupling := coupling) hoff₁ hon₁
  have h₂ := calibration_contains (source := source₂) (coupling := coupling) hoff₂ hon₂
  exact ⟨max_le h₁.1 h₂.1, le_min h₁.2 h₂.2⟩

theorem intersect_calibrations_width (delta₁ delta₂ epsilon : ℝ) :
    min (delta₁ + 2 * epsilon) (delta₂ + 2 * epsilon) -
      max (delta₁ - 2 * epsilon) (delta₂ - 2 * epsilon) ≤ 4 * epsilon := by
  linarith only [min_le_left (delta₁ + 2 * epsilon) (delta₂ + 2 * epsilon),
    le_max_left (delta₁ - 2 * epsilon) (delta₂ - 2 * epsilon)]

noncomputable def lowerBound (value high epsilon : ℝ) (action : Bool) : ℝ :=
  value - indicator action * high - epsilon

noncomputable def upperBound (value low epsilon : ℝ) (action : Bool) : ℝ :=
  value - indicator action * low + epsilon

theorem reading_bounds {source coupling error low high epsilon : ℝ} (action : Bool)
    (hcoupling : coupling ∈ Set.Icc low high) (herr : |error| ≤ epsilon) :
    let value := reading source coupling error action
    source ∈ Set.Icc (lowerBound value high epsilon action) (upperBound value low epsilon action) := by
  obtain ⟨hcl, hch⟩ := hcoupling
  obtain ⟨hel, heh⟩ := abs_le.mp herr
  cases action <;> dsimp only [reading, lowerBound, upperBound, indicator] <;>
    exact ⟨by linarith only [hch, heh], by linarith only [hcl, hel]⟩

theorem enclosure_width {value low high epsilon : ℝ} (action : Bool) (horder : low ≤ high) :
    upperBound value low epsilon action - lowerBound value high epsilon action ≤
      high - low + 2 * epsilon := by
  cases action <;> dsimp only [upperBound, lowerBound, indicator] <;> linarith only [horder]

/-- Classify only when the entire interval lies on the same side of one half.
At the boundary equality belongs to the positive decision. -/
noncomputable def classify (lower upper : ℝ) : Option Bool :=
  if (1 : ℝ) / 2 ≤ lower then some true
  else if upper < 1 / 2 then some false
  else none

noncomputable def classifyReading (value low high epsilon : ℝ) (action : Bool) : Option Bool :=
  classify (lowerBound value high epsilon action) (upperBound value low epsilon action)

theorem classify_sound {lower upper : ℝ} {source result : Bool}
    (hsource : indicator source ∈ Set.Icc lower upper)
    (hresult : classify lower upper = some result) :
    result = source := by
  obtain ⟨hl, hh⟩ := hsource
  cases source with
  | false =>
      simp only [indicator] at hl
      have hlo : ¬ (1 : ℝ) / 2 ≤ lower := by linarith only [hl]
      by_cases hup : upper < 1 / 2
      · rw [classify, ite_eq_right hlo, ite_eq_left hup] at hresult
        exact (Option.some.inj hresult).symm
      · rw [classify, ite_eq_right hlo, ite_eq_right hup] at hresult
        cases hresult
  | true =>
      simp only [indicator] at hh
      have hup : ¬ upper < (1 : ℝ) / 2 := by linarith only [hh]
      by_cases hlo : (1 : ℝ) / 2 ≤ lower
      · rw [classify, ite_eq_left hlo] at hresult
        exact (Option.some.inj hresult).symm
      · rw [classify, ite_eq_right hlo, ite_eq_right hup] at hresult
        cases hresult

theorem classify_complete {lower upper : ℝ} {source : Bool}
    (hsource : indicator source ∈ Set.Icc lower upper) (hwidth : upper - lower < 1 / 2) :
    classify lower upper = some source := by
  obtain ⟨hl, hh⟩ := hsource
  cases source with
  | false =>
      simp only [indicator] at hl
      have hlo : ¬ (1 : ℝ) / 2 ≤ lower := by linarith only [hl]
      have hup : upper < 1 / 2 := by linarith only [hl, hwidth]
      rw [classify, ite_eq_right hlo, ite_eq_left hup]
  | true =>
      simp only [indicator] at hh
      have hlo : (1 : ℝ) / 2 ≤ lower := by linarith only [hh, hwidth]
      rw [classify, ite_eq_left hlo]

theorem reading_sound {source action result : Bool} {coupling error low high epsilon : ℝ}
    (hcoupling : coupling ∈ Set.Icc low high) (herr : |error| ≤ epsilon)
    (hresult : classifyReading (reading (indicator source) coupling error action)
      low high epsilon action = some result) :
    result = source :=
  classify_sound (reading_bounds action hcoupling herr) hresult

theorem reading_complete {source action : Bool} {coupling error low high epsilon : ℝ}
    (hcoupling : coupling ∈ Set.Icc low high) (herr : |error| ≤ epsilon)
    (hwidth : high - low + 2 * epsilon < 1 / 2) :
    classifyReading (reading (indicator source) coupling error action) low high epsilon action =
      some source :=
  classify_complete (reading_bounds action hcoupling herr)
    ((enclosure_width action (hcoupling.1.trans hcoupling.2)).trans_lt hwidth)

theorem calibrated_reading_complete
    {source action : Bool} {calibrationSource coupling errorOff errorOn error epsilon : ℝ}
    (hoff : |errorOff| ≤ epsilon) (hon : |errorOn| ≤ epsilon) (herr : |error| ≤ epsilon)
    (hwidth : 6 * epsilon < 1 / 2) :
    let delta := calibrationDelta calibrationSource coupling errorOff errorOn
    classifyReading (reading (indicator source) coupling error action)
      (delta - 2 * epsilon) (delta + 2 * epsilon) epsilon action = some source := by
  intro delta
  refine reading_complete (calibration_contains hoff hon) herr ?_
  linarith only [hwidth]

end Research.LocalDynamics.DelayedSensor
