import Research.Framework

/-! # Kontakt und Rückkopplung in der Schläger-Ball-Welt -/

namespace Research.PaddleBall

/-- Der Schläger wird an beiden Rändern auf die erlaubte Mitte begrenzt. -/
def paddleStep (left right center movement : ℤ) : ℤ :=
  max left (min right (center + movement))

/-- Der Kontaktmechanismus vergleicht den Ballmittelpunkt an der
Schlägerebene mit der sichtbaren Schlägerbreite. -/
def catches (center radius ball : ℤ) : Prop :=
  center - radius ≤ ball ∧ ball ≤ center + radius

/-- Auch ein Schritt über den Rand lässt den Schläger vollständig im Feld. -/
theorem paddle_step_bounds {left right : ℤ} (ordered : left ≤ right)
    (center movement : ℤ) :
    left ≤ paddleStep left right center movement ∧
      paddleStep left right center movement ≤ right := by
  exact ⟨le_max_left _ _, max_le ordered (min_le_left _ _)⟩

/-- Leichter Übertritt wird am Rand gespiegelt, einschließlich des Übertrittsrests. -/
def reflect (left right value : ℤ) : ℤ :=
  if value < left then 2 * left - value
  else if right < value then 2 * right - value
  else value

/-- Ein Subschritt, der höchstens eine Feldbreite über einen Rand reicht,
landet nach Spiegelung wieder im Feld. -/
theorem reflection_bounds {left right value : ℤ}
    (low : 2 * left - right ≤ value) (high : value ≤ 2 * right - left) :
    left ≤ reflect left right value ∧ reflect left right value ≤ right := by
  unfold reflect
  split
  · omega
  · split <;> omega

/-- Rechtsbewegung kann genau dann einen neuen Treffer gewinnen,
wenn der Ball im neuen Intervall jenseits der alten rechten Kante liegt. -/
theorem right_step_gains_iff {center radius ball stride : ℤ}
    (forward : 0 ≤ stride) :
    (catches (center + stride) radius ball ∧ ¬catches center radius ball) ↔
      center + stride - radius ≤ ball ∧ center + radius < ball ∧
        ball ≤ center + stride + radius := by
  unfold catches
  omega

/-- Linksbewegung gewinnt nur auf der linken Seite. Beide Sätze
verwenden die effektive Bewegung nach der Randbegrenzung. -/
theorem left_step_gains_iff {center radius ball stride : ℤ}
    (forward : 0 ≤ stride) :
    (catches (center - stride) radius ball ∧ ¬catches center radius ball) ↔
      center - stride - radius ≤ ball ∧ ball < center - radius ∧
        ball ≤ center - stride + radius := by
  unfold catches
  omega

/-- Die langsamste erlaubte Angabe erreicht spätestens nach 128
Subschritten erstmals die Schlägerebene, solange sie abwärts läuft.
Eine horizontale Spiegelung verändert diese Bewegung nicht. -/
theorem first_contact_in_serve {start speed : ℤ}
    (spawn : 2 * 64 ≤ start) (slowest : 6 ≤ speed) :
    14 * 64 ≤ start + 128 * speed := by
  omega

end Research.PaddleBall
