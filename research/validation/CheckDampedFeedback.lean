import Mathlib

/-!
H199. Die Hemmung aus H136 betrifft die lokale Auslese. Wie in
CheckSequenceTail zählt der Antrieb vor der Plastizität. Das Lernen
verwendet die Rückmeldung der eigenen Taste und die aktiven Muster
wie in CheckFeedbackWindow. Wir vergleichen ganze Kontaktmatrizen
bei vorgegebenen Eingaben. Die lokalen Impulse entscheiden hier
weder über die nächste Taste noch über das nächste Bild.
-/
namespace Research.DampedFeedback
open Finset
open scoped symmDiff

abbrev Bahn := Fin 29
abbrev Kontakt := Fin 1024
abbrev Gewichte := Bahn → Kontakt → ℕ

structure Eingabe where
  muster : Finset Kontakt
  kopie : Option Bahn
  lernen : Bool

def leitend (w : Gewichte) (p : Bahn) := univ.filter fun i => 0 < w p i

def grund (w : Gewichte) (x : Eingabe) (p : Bahn) : ℤ :=
  (x.muster.card : ℤ) - 16 * ((x.muster ∆ leitend w p).card : ℤ)

def antrieb (gedaempft : Bool) (w : Gewichte) (x : Eingabe) (p : Bahn) : ℤ :=
  grund w x p - (if gedaempft = true ∧ x.kopie = some p then 128 else 0)

def update (w : Gewichte) (x : Eingabe) (p : Bahn) (i : Kontakt) :=
  if x.lernen = true ∧ x.kopie = some p then
    if i ∈ x.muster then min 4 (w p i + 1) else w p i - 1
  else w p i

/-- Beide Teile lesen dieselben alten Gewichte. Beim Lernen ist
die Kopie der ausgeführten Taste maßgeblich, auch ohne lokalen Impuls. -/
def schritt (d : Bool) (w : Gewichte) (x : Eingabe) : Gewichte × (Bahn → Bool) :=
  (update w x, fun p => decide (8 ≤ antrieb d w x p))

theorem begrenzt (w : Gewichte) (x : Eingabe) (p : Bahn) (i : Kontakt)
    (h : w p i ≤ 4) : update w x p i ≤ 4 := by
  unfold update
  split_ifs <;> omega

theorem impuls (d : Bool) (w : Gewichte) (x : Eingabe) (p : Bahn) :
    (schritt d w x).2 p = true ↔
      (if d = true ∧ x.kopie = some p then 136 else 8) ≤ grund w x p := by
  change decide (8 ≤ antrieb d w x p) = true ↔ _
  rw [decide_eq_true_iff, antrieb]
  split <;> omega

/-- Die Hemmung kann nur einen Impuls entfernen. Bei 136 bleibt
der Impuls auch bei Rückmeldung derselben Taste erhalten. -/
theorem ausfall (w : Gewichte) (x : Eingabe) (p : Bahn) :
    ((schritt false w x).2 p ≠ (schritt true w x).2 p ↔
      x.kopie = some p ∧ 8 ≤ grund w x p ∧ grund w x p ≤ 135) ∧
    ((schritt true w x).2 p = true → (schritt false w x).2 p = true) := by
  rw [ne_eq, Bool.eq_iff_iff]
  simp only [impuls]
  by_cases h : x.kopie = some p <;> simp [h]
  omega

def lauf (d : Bool) : Gewichte → List Eingabe → Gewichte × List (Bahn → Bool)
  | w, [] => (w, [])
  | w, x :: xs =>
    let jetzt := schritt d w x
    let rest := lauf d jetzt.1 xs
    (rest.1, jetzt.2 :: rest.2)

/-- Für jedes gemeinsame Präfix bleibt jedes einzelne Gewicht
gleich. Die Lernfreigabe darf von Fenster zu Fenster wechseln. -/
theorem vorgabe (w : Gewichte) (xs : List Eingabe) :
    (lauf false w xs).1 = (lauf true w xs).1 := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih (update w x)

theorem anschluss (d : Bool) (w : Gewichte) (xs ys : List Eingabe) :
    lauf d w (xs ++ ys) =
      ((lauf d (lauf d w xs).1 ys).1, (lauf d w xs).2 ++ (lauf d (lauf d w xs).1 ys).2) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, lauf, ih]

theorem letzte (d : Bool) (w : Gewichte) (xs : List Eingabe) (x : Eingabe) (p : Bahn) :
    ((lauf d w (xs ++ [x])).2.map fun f => f p).getLast? =
      some ((schritt d (lauf d w xs).1 x).2 p) := by
  rw [anschluss]
  simp [lauf]

/-- Exakter Vergleich nach einer beliebigen gemeinsamen Vorgeschichte. -/
theorem zeitpunkt (w : Gewichte) (xs : List Eingabe) (x : Eingabe) (p : Bahn) :
    let wert := grund (lauf false w xs).1 x p
    ((lauf false w (xs ++ [x])).2.map fun f => f p).getLast? ≠
        ((lauf true w (xs ++ [x])).2.map fun f => f p).getLast? ↔
      x.kopie = some p ∧ 8 ≤ wert ∧ wert ≤ 135 := by
  dsimp only
  rw [letzte, letzte, ← vorgabe w xs, ne_eq, Option.some.injEq]
  exact (ausfall _ _ _).1

section Beispiel

/-- Ein rechnerisches Beispiel mit 64 bereits leitenden Kontakten.
Die beiden Kopien in der zweiten Beobachtung sind Annahmen über
verschiedene eigene Tasten. Es wird keine Motorentscheidung hergeleitet. -/
def X : Finset Kontakt := univ.map (Fin.castLEEmb (by decide : 64 ≤ 1024))
def start : Gewichte := fun p i => if p = 0 ∧ i ∈ X then 1 else 0
def reiz (p : Bahn) : Eingabe := ⟨X, some p, true⟩

theorem beispiel :
    grund start (reiz 0) 0 = 64 ∧
    (schritt false start (reiz 0)).2 0 = true ∧
    (schritt true start (reiz 0)).2 0 = false ∧
    ∃ i, (lauf false start [reiz 0]).1 0 i = 2 ∧
      (lauf true start [reiz 0]).1 0 i = 2 ∧
      (lauf false start [reiz 0, reiz 0]).1 0 i = 3 ∧
      (lauf true start [reiz 0, reiz 1]).1 0 i = 2 := by
  have size : X.card = 64 := by simp [X]
  have alt : leitend start 0 = X := by
    ext i
    by_cases h : i ∈ X <;> simp [leitend, start, h]
  have wert : grund start (reiz 0) 0 = 64 := by
    simp [grund, reiz, alt, size]
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < X.card by omega)
  refine ⟨wert, ?_, ?_, i, ?_⟩
  · rw [impuls, wert]
    decide
  · rw [Bool.eq_false_iff, ne_eq, impuls, wert]
    decide
  · simp [lauf, schritt, update, start, reiz, hi]

theorem abweichung :
    (lauf false start [reiz 0, reiz 0]).1 ≠ (lauf true start [reiz 0, reiz 1]).1 := by
  obtain ⟨_, _, _, i, _, _, h, g⟩ := beispiel
  intro gleich
  rw [gleich, g] at h
  exact (by decide : (2 : ℕ) ≠ 3) h

end Beispiel
end Research.DampedFeedback
