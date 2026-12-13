import Mathlib

/-!
Autonomer sozialer und digitaler Wissenserwerb.
Ein kleines Prüfproblem mit fünf möglichen zyklischen Verschiebungen.
Der Prüfer kennt die Welt, das Modell erhält keine Lösungsdaten.
Die Begriffe beschreiben beobachtbare Bedingungen nach dem Entfernen
der Quellen. Es wird keine Schlussfolgerung im Netz implementiert.
-/
namespace Research.BrowserTransfer

abbrev Wert := ZMod 5

def wirkung (welt eingabe : Wert) := eingabe + welt

/-- Zwei fragliche Auskünfte lassen sich an einer unabhängig gemessenen
Wirkung unterscheiden, sofern eine davon die richtige Verschiebung nennt. -/
theorem pruefung (welt x a b : Wert) (verschieden : a ≠ b) (eine : a = welt ∨ b = welt) :
    (wirkung a x = wirkung welt x ∧ wirkung b x ≠ wirkung welt x) ∨
    (wirkung b x = wirkung welt x ∧ wirkung a x ≠ wirkung welt x) := by
  simp only [wirkung, add_right_inj]
  grind

/-- Die gleiche Wirkung an einer Stelle legt die Verschiebung bereits fest.
Die Einschränkung auf diese Familie ist wesentlich. -/
theorem uebertragung (welt vermutung probe : Wert)
    (passt : wirkung vermutung probe = wirkung welt probe) :
    ∀ x, wirkung vermutung x = wirkung welt x := by
  have h : vermutung = welt := add_left_cancel passt
  simp [h]

theorem gleiche_falsche_quellen (welt x : Wert) :
    ∃ a b, a = b ∧ wirkung a x ≠ wirkung welt x ∧ wirkung b x ≠ wirkung welt x := by
  refine ⟨welt + 1, welt + 1, rfl, ?_, ?_⟩ <;> simp [wirkung] <;> decide

/-- Eine neue Eingabe trennt die einfache Kopie von der Anwendung. -/
theorem keine_kopie (welt x y : Wert) (neu : x ≠ y) :
    wirkung welt x ≠ wirkung welt y := fun h => neu (add_right_cancel h)

/-- Ohne Einschränkung der Regelklasse kann dieselbe Probe täuschen. -/
theorem eine_probe_genuegt_nicht (welt x y : Wert) (neu : x ≠ y) :
    ∃ f : Wert → Wert, f x = wirkung welt x ∧ f y ≠ wirkung welt y :=
  ⟨fun _ => wirkung welt x, rfl, keine_kopie welt x y neu⟩

section Gedaechtnis
variable {S : Type} (stand : Wert → S) (pause : S → S) (teste : S → Wert → Option Wert)

/-- Der Test erhält nur den erhaltenen Zustand und eine neue Eingabe.
Alle anderen Ursachen einschließlich des Zufallsverlaufs sind gleich. -/
theorem erhalten (a b y : Wert)
    (ha : teste (pause (stand a)) y = some (wirkung a y))
    (hb : teste (pause (stand b)) y = some (wirkung b y))
    (gleich : pause (stand a) = pause (stand b)) : a = b := by
  rw [gleich, hb] at ha
  exact add_left_cancel (Option.some.inj ha.symm)

/-- Bei vollständiger Unterscheidung nach der Pause sind mindestens
fünf verschiedene erhaltene Zustände notwendig. -/
theorem mindestzahl [Fintype S] (y : Wert)
    (alle : ∀ a, teste (pause (stand a)) y = some (wirkung a y)) :
    5 ≤ Fintype.card S := by
  have inj : Function.Injective (pause ∘ stand) := by
    intro a b h
    exact erhalten stand pause teste a b y (alle a) (alle b) h
  simpa [Wert] using Fintype.card_le_of_injective _ inj

/-- Eine verborgene Abhängigkeit der Auswertungsumgebung von der Welt
würde selbst bei konstantem Netzstand einen Scheinerfolg erlauben. -/
theorem undichter_test (s : S) :
    ∃ f : Wert → S → Wert → Option Wert, ∀ a y, f a s y = some (wirkung a y) :=
  ⟨fun a _ y => some (wirkung a y), fun _ _ => rfl⟩

end Gedaechtnis
end Research.BrowserTransfer
