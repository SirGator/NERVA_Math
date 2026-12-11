import Research.Model.PaddleBall

/-! # Rückschlag und Rückkehr in der fortlaufenden Schläger-Ball-Welt -/

namespace Research.PaddleRally

/-- Der seitliche Auftreffversatz bestimmt den horizontalen Impuls.
Die ganzzahlige Division rundet zur Null. -/
def angledVelocity (incoming offset : ℤ) : ℤ :=
  max (-14) (min 14 (incoming + offset.tdiv 32))

theorem angled_velocity_bounds (incoming offset : ℤ) :
    -14 ≤ angledVelocity incoming offset ∧ angledVelocity incoming offset ≤ 14 := by
  exact ⟨le_max_left _ _, max_le (by decide) (min_le_left _ _)⟩

/-- Spiegelung der Auftrefflage und der eingehenden Geschwindigkeit spiegelt
die Rückschlagrichtung auch nach der Begrenzung. -/
theorem angled_velocity_mirror (incoming offset : ℤ) :
    angledVelocity (-incoming) (-offset) = -angledVelocity incoming offset := by
  unfold angledVelocity
  rw [Int.neg_tdiv, ← neg_add]
  set z := incoming + offset.tdiv 32
  by_cases low : z < -14
  · rw [min_eq_left (by omega : (14 : ℤ) ≤ -z), min_eq_right (by omega : z ≤ 14)]
    rw [max_eq_right (by decide : (-14 : ℤ) ≤ 14), max_eq_left (by omega : z ≤ -14)]
    decide
  · by_cases high : 14 < z
    · rw [min_eq_left (by omega : (14 : ℤ) ≤ z), min_eq_right (by omega : -z ≤ 14)]
      rw [max_eq_right (by decide : (-14 : ℤ) ≤ 14), max_eq_left (by omega : -z ≤ -14)]
    · rw [min_eq_right (by omega : z ≤ 14), min_eq_right (by omega : -z ≤ 14)]
      rw [max_eq_right (by omega : (-14 : ℤ) ≤ z), max_eq_right (by omega : (-14 : ℤ) ≤ -z)]

/-- Ballhöhe als Funktion des abgewickelten vertikalen Weges seit dem
Rückschlag. Bei 832 Einheiten wird die gegenüberliegende Kante erreicht. -/
def returnHeight (distance : ℤ) : ℤ :=
  if distance ≤ 832 then 896 - distance else 64 + (distance - 832)

theorem return_plane_not_reached_early {distance : ℤ} (departed : 0 < distance)
    (before : distance < 1664) :
    returnHeight distance < 896 := by
  unfold returnHeight
  split <;> omega

/-- Die nächste Kontaktebene liegt höchstens 30 vollen Bildintervallen
entfernt. Ein bereits im Kontaktbild zurückgelegter Weg verkürzt den Rest. -/
theorem next_contact_within_thirty_frames {traversed speed : ℤ}
    (progress : 0 ≤ traversed) (minSpeed : 7 ≤ speed) :
    896 ≤ returnHeight (traversed + 30 * 8 * speed) := by
  unfold returnHeight
  split <;> omega

end Research.PaddleRally
