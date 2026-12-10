import Research.Model.PaddleBall

/-! # Bildbasierte Rückkopplung für den Schläger -/

namespace Research.PaddleTracking

/-- Der Vergleich arbeitet auf diskreten Bildspalten mit einer Toleranz von einem Pixel. -/
def drive (paddle ball : ℤ) : ℤ :=
  if ball + 1 < paddle then -1
  else if paddle + 1 < ball then 1
  else 0

/-- Bei ruhendem Ball liegt jede Subpixelposition in der Bildtoleranz
im Kontaktbereich des Schlägers. -/
theorem hold_covers_current_pixel {paddle ball subpixel : ℤ}
    (low : 0 ≤ subpixel) (high : subpixel < 64)
    (hold : drive paddle ball = 0) :
    PaddleBall.catches (paddle * 64) 128 (ball * 64 + subpixel) := by
  unfold drive at hold
  unfold PaddleBall.catches
  split at hold
  · omega
  · split at hold <;> omega

/-- Bei einem gültigen Schlägerzentrum und einer sichtbaren Ballspalte verkürzt
ein ausgeführter, von null verschiedener Befehl den aktuellen Spaltenabstand. -/
theorem motion_reduces_current_error {paddle ball : ℤ}
    (pl : 2 ≤ paddle) (pr : paddle ≤ 13) (bl : 1 ≤ ball) (br : ball ≤ 14)
    (moving : drive paddle ball ≠ 0) :
    |ball - PaddleBall.paddleStep 2 13 paddle (drive paddle ball)| + 1 =
      |ball - paddle| := by
  unfold drive at moving ⊢
  unfold PaddleBall.paddleStep
  by_cases left : ball + 1 < paddle
  · simp only [left, ite_true]
    rw [min_eq_right (by omega), max_eq_right (by omega)]
    rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
    omega
  · by_cases right : paddle + 1 < ball
    · simp only [left, right, ite_false, ite_true]
      rw [min_eq_right (by omega), max_eq_right (by omega)]
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      omega
    · simp [left, right] at moving

/-- Ein Wechsel auf die jenseitige Seite der Toleranz ändert beim nächsten Bild
das Bewegungszeichen. Die Schlägerposition darf sich dabei ebenfalls ändern. -/
theorem new_view_reverses_drive {p₁ b₁ p₂ b₂ : ℤ}
    (left : b₁ + 1 < p₁) (right : p₂ + 1 < b₂) :
    drive p₁ b₁ = -1 ∧ drive p₂ b₂ = 1 := by
  have notLeft : ¬ b₂ + 1 < p₂ := by omega
  simp [drive, left, right, notLeft]

end Research.PaddleTracking
