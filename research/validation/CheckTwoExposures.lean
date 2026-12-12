import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Basic

/-!
H141. Wir betrachten genau zwei Lernereignisse derselben Rückmeldezelle.
Zwischen beiden bleiben ihre Kontakte unverändert. Die Reizfolge und
die konkreten Kanalzahlen sind Voraussetzungen aus der Messung.
-/
namespace Research.TwoExposures
open Finset
open scoped symmDiff

abbrev Gewicht := Fin 5

def lernen (aktiv : Bool) (w : Gewicht) : Gewicht :=
  if aktiv then ⟨min 4 (w.val + 1), by omega⟩ else ⟨w.val - 1, by omega⟩

theorem zwei (a b : Bool) :
    (0 < (lernen b (lernen a 0)).val ↔ b = true) ∧
    ((lernen b (lernen a 0)).val = 2 ↔ a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

/-- Bei beliebigem Anfangsgewicht setzt sich die zweite Eingabe beim
Kontaktstatus genau dann immer durch, wenn das Anfangsgewicht null ist. -/
theorem voraussetzung (w : Gewicht) :
    (∀ a b, 0 < (lernen b (lernen a w)).val ↔ b = true) ↔ w = 0 := by
  constructor
  · intro h
    have test := h true false
    simp [lernen] at test
    apply Fin.ext
    change w.val = 0
    omega
  · rintro rfl a b
    exact (zwei a b).1

variable {I : Type} [DecidableEq I] [Fintype I]

def folge (A B : Finset I) (i : I) :=
  lernen (decide (i ∈ B)) (lernen (decide (i ∈ A)) 0)

def leitend (A B : Finset I) := univ.filter fun i => 0 < (folge A B i).val
def doppelt (A B : Finset I) := univ.filter fun i => (folge A B i).val = 2

theorem muster (A B : Finset I) : leitend A B = B ∧ doppelt A B = A ∩ B := by
  constructor
  · ext i
    simpa [leitend, folge] using (zwei (decide (i ∈ A)) (decide (i ∈ B))).1
  · ext i
    rw [doppelt, mem_filter, mem_inter]
    simpa [folge] using (zwei (decide (i ∈ A)) (decide (i ∈ B))).2

theorem vertauscht (A B : Finset I) :
    leitend A B = B ∧ leitend B A = A ∧ doppelt B A = doppelt A B := by
  rw [(muster A B).1, (muster B A).1, (muster B A).2, (muster A B).2, inter_comm]
  exact ⟨rfl, rfl, rfl⟩

/-- Antrieb in Sechzehnteln ohne weitere Hemmung bei der Abfrage. -/
def antrieb (C X : Finset I) : ℤ := (X.card : ℤ) - 16 * ((C ∆ X).card : ℤ)

theorem ruecktaste (B H : Finset I) (b : B.card = 107) (h : H.card = 82)
    (abstand : (H ∆ B).card = 29) :
    antrieb (leitend B H) B = -357 ∧ antrieb (leitend B H) B < 8 ∧
    antrieb (leitend B H) H = 82 ∧ 8 ≤ antrieb (leitend B H) H := by
  rw [(muster B H).1]
  simp [antrieb, b, h, abstand]

end Research.TwoExposures
