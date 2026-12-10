import Research.Model.PaddleBall

/-! # Bewegungsverlauf und vorauseilende Aktion in der Schläger-Ball-Welt -/

namespace Research.PaddleForecast

open Research.PaddleBall

/-- Der aktuelle Bildmittelpunkt enthält keinen Bewegungsvektor.
Beide Seiten teilen die Mitte auf Zeile acht und denselben Schläger. -/
def visibleNow (lane : ℤ) (_direction : Bool) : ℤ × ℤ × ℤ :=
  (lane, 8, 7)

/-- Eine abwärts fliegende Angabe erreicht die Schlägerebene im ersten
Subschritt, der die Distanz vom aktuellen Bild überbrückt. -/
def stepsToContact (fraction : ℤ) : ℤ :=
  (384 - fraction + 7) / 8

def leftContact (lane fraction : ℤ) : ℤ :=
  reflect 64 896 (64 * lane + fraction - 8 * stepsToContact fraction)

def rightContact (lane fraction : ℤ) : ℤ :=
  reflect 64 896 (64 * lane + fraction + 8 * stepsToContact fraction)

/-- Innerhalb des verwendeten Subpixelbereichs fällt der erste Kontakt
ins sechste Bildintervall nach der gemeinsamen Ansicht. -/
theorem contact_in_sixth_frame {fraction : ℤ}
    (low : 32 ≤ fraction) (high : fraction ≤ 56) :
    40 < stepsToContact fraction ∧ stepsToContact fraction ≤ 48 := by
  unfold stepsToContact
  omega

/-- Die vier Versuchsbahnen trennen ihre Kontaktorte
deutlich stärker als die Schlägerbreite. -/
theorem separated_contacts {lane fraction : ℤ}
    (lane_pos : lane = 6 ∨ lane = 8) (low : 32 ≤ fraction) (high : fraction ≤ 56) :
    (0 ≤ leftContact lane fraction ∧ leftContact lane fraction ≤ 4 * 64) ∧
      (10 * 64 ≤ rightContact lane fraction ∧ rightContact lane fraction ≤ 14 * 64) := by
  constructor
  · rcases lane_pos with rfl | rfl <;>
      unfold leftContact reflect stepsToContact <;>
      (split; · omega
       · split <;> omega)
  · rcases lane_pos with rfl | rfl <;>
      unfold rightContact reflect stepsToContact <;>
      (split; · omega
       · split <;> omega)

/-- Beide Flugrichtungen teilen das aktuelle Bild, aber eine einzige
Schlägerstellung kann ihre beiden Kontaktorte nicht gleichzeitig abdecken. -/
theorem current_view_ambiguous {lane fraction : ℤ}
    (lane_pos : lane = 6 ∨ lane = 8) (low : 32 ≤ fraction) (high : fraction ≤ 56) :
    visibleNow lane false = visibleNow lane true ∧
      ∀ center, ¬(catches center 128 (leftContact lane fraction) ∧
        catches center 128 (rightContact lane fraction)) := by
  obtain ⟨hl, hr⟩ := separated_contacts lane_pos low high
  refine ⟨rfl, ?_⟩
  intro center both
  unfold catches at both
  omega

/-- Dieselbe begrenzte Schlägerregel erreicht die beiden Zielmitten
mit fünf aufeinanderfolgenden A- beziehungsweise D-Aktionen. -/
theorem five_moves_reach_centers :
    ((fun x : ℤ => paddleStep 2 13 x (-1))^[5]) 7 = 2 ∧
      ((fun x : ℤ => paddleStep 2 13 x 1)^[5]) 7 = 12 := by
  decide

/-- Nach einem Beobachtungsintervall bleiben fünf Bewegungen um je
einen Pixel. Aus der Mitte sieben decken sie die richtige Seite ab. -/
theorem five_moves_cover {lane fraction : ℤ}
    (lane_pos : lane = 6 ∨ lane = 8) (low : 32 ≤ fraction) (high : fraction ≤ 56) :
    catches (2 * 64) 128 (leftContact lane fraction) ∧
      catches (12 * 64) 128 (rightContact lane fraction) := by
  obtain ⟨hl, hr⟩ := separated_contacts lane_pos low high
  unfold catches
  omega

/-- Die ältere Afferenz bleibt mit dem verwendeten Versatz früh.
Unveränderte Detektorlatenz und die kurze Afferenz liegen im selben
Bestätigungsfenster. -/
theorem jitter_keeps_arrival_early {jitter : ℤ}
    (early : -55 ≤ jitter) (late : jitter ≤ 55) :
    0 < 380 - jitter ∧ 380 - jitter < 800 ∧
      0 < 440 - jitter ∧ 440 - jitter < 800 := by
  omega

end Research.PaddleForecast
