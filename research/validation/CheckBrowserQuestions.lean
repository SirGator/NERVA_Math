import Mathlib

/-!
Eigenständige Informationssuche im Browser. Zwei unabhängig variierte
Verschiebungen auf Fünferringen, eine für den gesuchten und eine
für den anderen Ring. Der volle Vergleich enthält alle 25 Welten.
Die Mathematik beschreibt die Auswertung. Sie gibt NERVA keine Antwort.
-/
namespace Research.BrowserQuestions
open Finset

abbrev Punkt := ZMod 5
def ziel (start regel : Punkt) : Punkt := start + regel

/-- Pro Wert der anderen Verschiebung kann jede identische Antwort
höchstens eine Welt treffen. Auch Schweigen ist möglich. -/
theorem blind (start : Punkt) (antwort : Option Punkt) :
    (univ.filter fun r => antwort = some (ziel start r)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  exact add_left_cancel (Option.some.inj
    ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))

def treffer (start : Punkt) (antwort : Punkt → Punkt → Option Punkt) : ℕ :=
  ∑ s : Punkt, (univ.filter fun r => antwort r s = some (ziel start r)).card

/-- Ein fremder Hinweis darf beliebig ausgewertet werden. Wenn das
gesamte verfügbare Wissen je s von r unabhängig bleibt, kann der Leser
höchstens fünf von 25 Aufgaben lösen. Das ist keine statistische
Schätzung und gilt nicht bei einem weiteren Informationsweg. -/
theorem fremde_auskunft {S : Type} (start : Punkt) (wissen : Punkt → Punkt → S)
    (test : S → Option Punkt)
    (gleich : ∀ s r, wissen r s = wissen 0 s) :
    treffer start (fun r s => test (wissen r s)) ≤ 5 := by
  calc
    _ ≤ ∑ _s : Punkt, 1 := by
      apply sum_le_sum
      intro s _
      simp only [gleich s]
      exact blind start (test (wissen 0 s))
    _ = 5 := by simp [Punkt]

/-- Wird der jeweils passende Hinweis dauerhaft erhalten und angewendet,
ist das Ziel erreichbar. Hier wird nur die Lösbarkeit geprüft. -/
theorem passende_auskunft (start : Punkt) :
    treffer start (fun r _ => some (ziel start r)) = 25 := by
  simp [treffer, Punkt]

/-- Ein problematisches Design. Sogar mit zwei immer verschiedenen
Hinweisen wäre die gesamte Reihe trivial, sobald der fremde Ring
konstant um eins versetzt ist und der Leser den Versatz kennt. -/
theorem gekoppelt (start : Punkt) :
    ∃ (fremd : Punkt → Punkt) (leser : Punkt → Punkt),
      (∀ r, fremd r ≠ r) ∧ (∀ r, leser (fremd r) = ziel start r) := by
  refine ⟨fun r => r + 1, fun s => ziel start (s - 1), ?_, ?_⟩
  · intro r
    simp
    decide
  · intro r
    simp

/-- Auch bei vollständiger Übertragung muss man keine Frage gestellt
haben, wenn die erste Information schon hinreichte. -/
theorem eindeutig (start : Punkt) (erst : Punkt → Punkt) (genug : ∀ r, erst r = r) :
    treffer start (fun r _ => some (ziel start (erst r))) = 25 := by
  simpa only [genug] using passende_auskunft start

end Research.BrowserQuestions
