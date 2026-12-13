import Mathlib

/-!
H182. T indiziert die Beobachtungsfenster, J die Bildkontakte.
In Fenster t ist x t das verzögerte Bild und z t die lokale Erregung.
Beide Zellen sehen dieselben Bilder in derselben Zuordnung und dieselbe
Abfrage q. Die Rechnung verwendet exakte ganze Zahlen und feste Folgen.
Sie erfasst weder eine Rückwirkung auf spätere Eingaben noch die Motorwahl.
-/
namespace Research.PanelDrive
open Finset

variable {T J : Type} [Fintype T] (x : T → J → ℤ) (q : J → ℤ)

def X (j : J) := ∑ t, x t j

def C (z : T → ℤ) (j : J) :=
  (Fintype.card T : ℤ) * (∑ t, x t j * z t) - X x j * (∑ t, z t)

def Y (j : J) := (Fintype.card T : ℤ) * q j - X x j

theorem koeffizient (z : T → ℤ) (j : J) :
    C x z j = ∑ t, z t * Y x (x t) j := by
  unfold C Y
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  ring

variable [Fintype J]

def I (z : T → ℤ) := ∑ j, C x z j * Int.sign (Y x q j)

/-- Dieser Faktor hängt allein von Bildgeschichte und Abfrage ab.
Der Wert Y = 0 trägt unabhängig von der Erregung null bei. -/
def fenster (t : T) := ∑ j, Y x (x t) j * Int.sign (Y x q j)

theorem zerlegung (z : T → ℤ) :
    I x q z = ∑ t, z t * fenster x q t := by
  simp only [I, koeffizient, fenster, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Jeder Summand ist die Differenz der Erregungen im selben Fenster
mal der über alle Kontakte summierte Bildbeitrag dieses Fensters. -/
theorem differenz (z₁ z₂ : T → ℤ) :
    I x q z₁ - I x q z₂ =
      ∑ t, (z₁ t - z₂ t) * ∑ j,
        ((Fintype.card T : ℤ) * x t j - X x j) * Int.sign (Y x q j) := by
  rw [zerlegung, zerlegung, ← sum_sub_distrib]
  simp only [← sub_mul, fenster, Y]

theorem nullsumme : ∑ t, fenster x q t = 0 := by
  have h (j : J) : ∑ t, Y x (x t) j = 0 := by
    simp only [Y, X, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sub_self]
  unfold fenster
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← sum_mul, h, zero_mul]

/-- Ein konstanter Zusatz verschwindet. Ein über alle Fenster gleicher
Faktor skaliert den Strom auch bei negativer oder verschwindender Skala. -/
theorem affin (z : T → ℤ) (a b : ℤ) :
    I x q (fun t => a * z t + b) = a * I x q z := by
  rw [zerlegung, zerlegung]
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, nullsumme, mul_zero, add_zero]

theorem vorzeichen (z : T → ℤ) (a b : ℤ) (ha : 0 < a) :
    Int.sign (I x q (fun t => a * z t + b)) = Int.sign (I x q z) := by
  rw [affin, Int.sign_mul, Int.sign_eq_one_of_pos ha, one_mul]

/-- Für die langsame Rate genügt Gleichheit des Stroms mit null. -/
theorem rate (z : T → ℤ) (a b : ℤ) (ha : 0 < a) :
    0 ≤ I x q (fun t => a * z t + b) ↔ 0 ≤ I x q z := by
  rw [affin, mul_nonneg_iff_of_pos_left ha]

def anwesend (z : T → ℤ) (t : T) : ℤ := if 0 < z t then 1 else 0

/-- Die Sättigung erfolgt in jedem einzelnen Fenster vor der Bildung
der Summen. Die Voraussetzung vergleicht die zeitliche Lage der Aktivität. -/
theorem saettigung (z₁ z₂ : T → ℤ) (h : ∀ t, 0 < z₁ t ↔ 0 < z₂ t) :
    I x q (anwesend z₁) = I x q (anwesend z₂) := by
  have gleich : anwesend z₁ = anwesend z₂ := by
    funext t
    simp only [anwesend, h t]
  rw [gleich]

/-- Ein Stromunterschied nach der Sättigung erfordert mindestens
ein Fenster mit verschiedener Anwesenheit und wirksamem Bildbeitrag. -/
theorem notwendig (z₁ z₂ : T → ℤ)
    (h : I x q (anwesend z₁) ≠ I x q (anwesend z₂)) :
    ∃ t, ¬ (0 < z₁ t ↔ 0 < z₂ t) ∧ fenster x q t ≠ 0 := by
  by_contra fehlt
  apply h
  apply sub_eq_zero.mp
  rw [zerlegung, zerlegung, ← sum_sub_distrib]
  apply sum_eq_zero
  intro t _
  by_cases gleich : 0 < z₁ t ↔ 0 < z₂ t
  · simp [anwesend, gleich]
  · have null : fenster x q t = 0 := by
      by_contra hn
      exact fehlt ⟨t, gleich, hn⟩
    rw [null, mul_zero, mul_zero, sub_self]

/-- Zwei Fenster, ein Kontakt. Beide Zellen sind je einmal aktiv.
Die Lage des aktiven Fensters kehrt das Vorzeichen des Stroms um. -/
theorem gleiche_anzahl :
    let bilder : Fin 2 → Unit → ℤ := ![fun _ => 0, fun _ => 1]
    let frage : Unit → ℤ := fun _ => 1
    let a : Fin 2 → ℤ := ![0, 4]
    let b : Fin 2 → ℤ := ![4, 0]
    (∑ t, anwesend a t) = (∑ t, anwesend b t) ∧
      I bilder frage (anwesend a) = 1 ∧ I bilder frage (anwesend b) = -1 := by
  simp only [I, C, X, Y, Fin.sum_univ_two]
  norm_num [anwesend]

end Research.PanelDrive
