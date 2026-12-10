import Mathlib

/-! # Lokale Bestätigung verzögerter Vorhersageafferenzen -/

namespace Research.RecruitedForecastAdaptation

/-- Eine separat eintreffende lokale Beobachtung bestätigt eine frühere
Ankunft nur strikt innerhalb des Beobachtungsfensters. -/
def Confirms (arrival observation window : ℕ) : Prop :=
  arrival < observation ∧ observation < arrival + window

theorem same_time_cannot_confirm (arrival window : ℕ) :
    ¬ Confirms arrival arrival window := by
  simp [Confirms]

theorem expired_arrival_cannot_confirm {arrival observation window : ℕ}
    (h : arrival + window ≤ observation) : ¬ Confirms arrival observation window :=
  fun confirmed => (not_lt_of_ge h) confirmed.2

/-- Reelle weiche Gewichtsänderung für den Abstand zur unteren Schranke
nach einer unbestätigten Ankunft mit angefordertem Betrag `step`. -/
noncomputable def remaining (step room : ℝ) : ℝ :=
  if 0 < room then room * Real.exp (-step / room) else 0

theorem remaining_le_scaled {step room capacity : ℝ}
    (hstep : 0 ≤ step) (hroom : 0 ≤ room) (hcap : room ≤ capacity) :
    remaining step room ≤ room * Real.exp (-step / capacity) := by
  by_cases h : 0 < room
  · rw [remaining, ite_eq_left h]
    apply mul_le_mul_of_nonneg_left _ hroom
    apply Real.exp_le_exp.mpr
    have hdiv := div_le_div_of_nonneg_left hstep h hcap
    simpa [neg_div] using neg_le_neg hdiv
  · simp [remaining, le_antisymm (le_of_not_gt h) hroom]

/-- Die weiche Schranke verhindert einen Vorzeichenwechsel und liefert
eine geometrische obere Schranke nach wiederholt fehlender Bestätigung. -/
theorem repeated_depression_bound {step room capacity : ℝ}
    (hstep : 0 ≤ step) (hroom : 0 ≤ room) (hcap : room ≤ capacity) (n : ℕ) :
    let result := (remaining step)^[n] room
    0 ≤ result ∧ result ≤
      capacity * (Real.exp (-step / capacity)) ^ n := by
  dsimp only
  let q := Real.exp (-step / capacity)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hstep) (hroom.trans hcap))
  induction n with
  | zero => simpa using And.intro hroom hcap
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let current := (remaining step)^[n] room
    have hbound : current ≤ capacity := ih.2.trans
      (mul_le_of_le_one_right (hroom.trans hcap) (pow_le_one₀ hq hq₁))
    constructor
    · unfold remaining
      split <;> positivity
    · calc
        remaining step current ≤ current * q := remaining_le_scaled hstep ih.1 hbound
        _ ≤ capacity * q ^ n * q := mul_le_mul_of_nonneg_right ih.2 hq
        _ = capacity * q ^ (n + 1) := by rw [pow_succ, mul_assoc]

/-- Die Vorhersage verliert ihre Gewichtsstütze, sobald die obere
Schranke für den Restabstand unter die Feuerschwelle fällt. -/
theorem obsolete_weight_below_threshold {step room capacity floor threshold : ℝ}
    (hstep : 0 ≤ step) (hroom : 0 ≤ room) (hcap : room ≤ capacity) (n : ℕ)
    (hc : floor + capacity * (Real.exp (-step / capacity)) ^ n < threshold) :
    floor + (remaining step)^[n] room < threshold := by
  have remainingBound := (repeated_depression_bound hstep hroom hcap n).2
  linarith

end Research.RecruitedForecastAdaptation
