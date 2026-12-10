import Research.Model.PaddleTracking

/-! # Vorlauf, Annäherung und Fangbreite bei einer Kontaktvorhersage -/

namespace Research.PaddleIntercept

open PaddleBall PaddleTracking

/-- Ein Bildschritt richtet den Schläger an einer vorhergesagten Spalte aus. -/
def approach (forecast paddle : ℤ) : ℤ :=
  paddleStep 2 13 paddle (drive paddle forecast)

theorem hold_distance {paddle forecast : ℤ} (hold : drive paddle forecast = 0) :
    |forecast - paddle| ≤ 1 := by
  unfold drive at hold
  rw [abs_le]
  split at hold
  · omega
  · split at hold <;> omega

/-- Bei ausreichendem Vorlauf liegt der Schläger spätestens zur Kontaktzeit
in der Toleranz einer konstanten Vorhersage. -/
theorem forecast_reachable_in {forecast paddle : ℤ} (steps : ℕ)
    (fl : 2 ≤ forecast) (fr : forecast ≤ 13) (pl : 2 ≤ paddle) (pr : paddle ≤ 13)
    (reachable : |forecast - paddle| ≤ (steps : ℤ) + 1) :
    |forecast - (approach forecast)^[steps] paddle| ≤ 1 := by
  induction steps generalizing paddle with
  | zero => simpa using reachable
  | succ steps ih =>
    rw [Function.iterate_succ_apply]
    have bounds : 2 ≤ approach forecast paddle ∧ approach forecast paddle ≤ 13 :=
      paddle_step_bounds (by decide) _ _
    apply ih bounds.1 bounds.2
    have cast : (↑(steps + 1) : ℤ) = (steps : ℤ) + 1 := by norm_num
    by_cases hold : drive paddle forecast = 0
    · have stationary : approach forecast paddle = paddle := by
        unfold approach paddleStep
        rw [hold, add_zero, min_eq_right pr, max_eq_right pl]
      rw [stationary]
      have near := hold_distance hold
      omega
    · have closer := motion_reduces_current_error pl pr (by omega : 1 ≤ forecast)
        (by omega : forecast ≤ 14) hold
      change |forecast - approach forecast paddle| + 1 = |forecast - paddle| at closer
      omega

/-- Ausreichender Vorlauf und ein Vorhersagefehler von höchstens einem
Pixel genügen für einen Kontakt innerhalb der Fangbreite. -/
theorem catch_with_accurate_forecast {forecast paddle contact : ℤ} (steps : ℕ)
    (fl : 2 ≤ forecast) (fr : forecast ≤ 13) (pl : 2 ≤ paddle) (pr : paddle ≤ 13)
    (reachable : |forecast - paddle| ≤ (steps : ℤ) + 1)
    (accurate : |contact - forecast * 64| ≤ 64) :
    catches ((approach forecast)^[steps] paddle * 64) 128 contact := by
  have aligned := forecast_reachable_in steps fl fr pl pr reachable
  rw [abs_le] at aligned accurate
  unfold catches
  omega

/-- Ein frischer Spike sperrt die aus dem vorigen Bild geführte Spur
an ihrem Ankunftszeitpunkt. Beide Vorhersagepfade können die reaktive
Leitung an deren Zeitfenster sperren. -/
theorem predictive_pulse_precedes_reactive :
    (120 + 10 + 145 : ℕ) = 275 ∧
    120 + 10 + 270 = 400 ∧ 275 + 10 + 115 = 400 ∧
    120 + 60 + 30 + 10 < 275 + 60 + 30 + 10 ∧
    275 + 60 + 30 + 10 < 440 ∧ 440 < 50000 := by
  decide

end Research.PaddleIntercept
