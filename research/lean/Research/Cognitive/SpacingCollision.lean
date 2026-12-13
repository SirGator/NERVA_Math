import Std

/-! # Mehrdeutige Abstände bei einem geteilten lokalen Leser

Wir fixieren den Lernstand und die Abfrage nach dem ersten Zeichen.
Die sieben zulässigen Zentren liegen im Streifen an den Stellen 14 bis
20. Der lokale Leser erhält alle sieben Werte im Radius drei, sogar den
des Zentrums. Er erhält weder die absolute Adresse noch eine gesonderte
Anzeige, welche Nachbarn selbst als Zentren zugelassen sind. -/

namespace Research.Cognitive.SpacingCollision

abbrev Strip := Fin 40 → Nat
abbrev Window := Fin 7 → Nat

/-- Der Fensterindex 0 bedeutet Abstand −3, der Index 3 das Zentrum. -/
def window (s : Strip) (i : Fin 7) : Window :=
  fun d => s ⟨11 + i.val + d.val, by omega⟩

/-- Genau ein Signal vom Ziel und keines von den übrigen Orten.
Der Leser ist für alle Orte gleich und die Signale werden additiv
gesammelt. Eine nachfolgende globale Auswahl ist ausgeschlossen. -/
def StrictFirst (fire : Window → Nat) (s : Strip) : Prop :=
  ∀ i, fire (window s i) = if i = 0 then 1 else 0

/-- Das Wort lautet x y x y x y z. Der Hintergrund setzt das Motiv
fort. Mit x = 0, y = 1 und z = 2 liegen alle Zeichen im vertrauten
Alphabet und die Enden sind verschieden. Beide Marken tragen den Wert
10. Nur ihr Abstand ändert sich zwischen den beiden Layouts. -/
def strip (gap x y z : Nat) : Strip := fun k =>
  if k.val = 14 - gap ∨ k.val = 20 + gap then 10
  else if k.val = 20 then z
  else if k.val % 2 = 0 then x else y

/-- Beide Fenster enthalten genau die Folge 10 x y x y x y. -/
theorem same_window (x y z : Nat) :
    window (strip 3 x y z) 0 = window (strip 1 x y z) 2 := by
  apply funext
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i => Fin.elim0 i⟩

/-- Bei überlappenden Alphabeten gibt es daher für jeden festen
deterministischen Leser ein unvereinbares Paar. Der Satz behauptet
keine Häufigkeit für eine bestimmte Stichprobe. -/
theorem no_joint_local (fire : Window → Nat) (x y z : Nat) :
    ¬ (StrictFirst fire (strip 3 x y z) ∧ StrictFirst fire (strip 1 x y z)) := by
  rintro ⟨far, near⟩
  have one : fire (window (strip 3 x y z) 0) = 1 := far 0
  have zero : fire (window (strip 1 x y z) 2) = 0 := near 2
  rw [same_window, zero] at one
  contradiction

/-- Auch bei neuen Zeichen stört ein weiterhin wirksamer Kontakt zur
Marke bei −3, sofern er allein schon eine Ausgabe auslöst. Bei Abstand
eins erreicht er die dritte Stelle des Wortes. -/
theorem old_marker_conflict {fire : Window → Nat}
    (passes : ∀ w : Window, w 0 = 10 → fire w ≠ 0)
    {s : Strip} (near : s 13 = 10) : ¬ StrictFirst fire s := by
  intro success
  exact passes (window s 2) near (success 2)

/-- Gegenprobe für das getrennte Testalphabet. Der direkte linke
Nachbar identifiziert den Anfang schon durch seinen Wertebereich. -/
def by_alphabet (w : Window) : Nat :=
  if 6 ≤ w 2 ∧ w 2 < 10 then 0 else 1

/-- Bei Wörtern aus 6 bis 9 genügt ein einziger Nachbar, wenn links
vor dem Wort Hintergrund aus 0 bis 5 oder die Marke 10 steht.
Das beschreibt eine mögliche Auslese. Ob sie gelernt wird, bleibt offen. -/
theorem disjoint_suffices (s : Strip) (before : s 13 < 6 ∨ s 13 = 10)
    (word : ∀ k : Fin 40, 14 ≤ k.val → k.val ≤ 20 → 6 ≤ s k ∧ s k < 10) :
    StrictFirst by_alphabet s := by
  intro i
  by_cases h : i = 0
  · subst i
    have outside : ¬ (6 ≤ s 13 ∧ s 13 < 10) := by omega
    change (if 6 ≤ s 13 ∧ s 13 < 10 then 0 else 1) = 1
    exact ite_eq_right outside
  · rw [ite_eq_right h]
    unfold by_alphabet
    apply ite_eq_left
    exact word ⟨11 + i.val + 2, by omega⟩ (by simp; omega) (by simp; omega)

end Research.Cognitive.SpacingCollision
