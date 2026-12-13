import Mathlib

/-!
H193. Die lokale Regel betrifft eine einzelne Bahn. Nur die Kopie
der zugehörigen Taste verändert die Zähler. Die spätere Prüfung
liest bei fester Schwelle ohne Tastenkopie und ohne weiteres Lernen.
Die Größen der beobachteten Mustermengen sind Messvoraussetzungen.
Eine eindeutige Wahl unter allen Bahnen folgt daraus nicht.
-/
namespace Research.BoundaryFeedback
open Finset
open scoped symmDiff

variable {I : Type} [DecidableEq I]

def antrieb (C X : Finset I) : ℤ := (X.card : ℤ) - 16 * ((C ∆ X).card : ℤ)

private theorem schnitt (C X : Finset I) :
    antrieb C X = 32 * ((C ∩ X).card : ℤ) - 16 * (C.card : ℤ) - 15 * (X.card : ℤ) := by
  have disj : Disjoint (C \ X) (X \ C) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have hc := card_inter_add_card_sdiff C X
  have hx := card_inter_add_card_sdiff X C
  rw [inter_comm X C] at hx
  rw [antrieb, Finset.symmDiff_def, card_union_of_disjoint disj]
  omega

/-- E enthält ausschließlich neue leitende Kontakte. Jeder passende
Kontakt erhöht den Antrieb um 16, jeder unpassende senkt ihn um 16. -/
theorem zusaetzlich (C X E : Finset I) (h : Disjoint C E) :
    antrieb (C ∪ E) X = antrieb C X + 16 * (((E ∩ X).card : ℤ) - (E \ X).card) := by
  have hi : Disjoint (C ∩ X) (E ∩ X) := h.mono inter_subset_left inter_subset_left
  have := card_inter_add_card_sdiff E X
  rw [schnitt, schnitt, union_inter_distrib_right, card_union_of_disjoint hi,
    card_union_of_disjoint h]
  omega

theorem vollstaendig (X Y : Finset I) :
    antrieb (X ∪ Y) X = (X.card : ℤ) - 16 * ((Y \ X).card : ℤ) := by
  have he : (X ∪ Y) ∆ X = Y \ X := by
    ext i
    simp only [mem_symmDiff, mem_sdiff, mem_union]
    tauto
  rw [antrieb, he]

/-- Sind alle 78 erwarteten Muster vorhanden, sind höchstens vier
weitere Kontakte mit der lokalen Feuerschwelle acht vereinbar. -/
theorem l_grenze (L Y : Finset I) (hl : L.card = 78) :
    8 ≤ antrieb (L ∪ Y) L ↔ (Y \ L).card ≤ 4 := by
  rw [vollstaendig, hl]
  omega

/-- Nur die gerade rückgemeldete Bahn erhält ein Update.
Die Subtraktion in ℕ sättigt bei null. -/
def lernen (X : Finset I) (kopie : Bool) (w : I → ℕ) (i : I) :=
  if kopie then (if i ∈ X then min 4 (w i + 1) else w i - 1) else w i

theorem ohne_kopie (X : Finset I) (w : I → ℕ) : lernen X false w = w := rfl

theorem begrenzt (X : Finset I) (k : Bool) (w : I → ℕ) (h : ∀ i, w i ≤ 4) (i : I) :
    lernen X k w i ≤ 4 := by
  have := h i
  unfold lernen
  split_ifs <;> omega

def wiederholt (X : Finset I) (n : ℕ) := (lernen X true)^[n] (fun _ => 0)

theorem staerke (X : Finset I) (n : ℕ) (i : I) :
    wiederholt X n i = if i ∈ X then min 4 n else 0 := by
  induction n with
  | zero => simp [wiederholt]
  | succ n ih =>
    have h : wiederholt X (n+1) = lernen X true (wiederholt X n) :=
      Function.iterate_succ_apply' _ _ _
    rw [h, lernen, ih]
    by_cases hi : i ∈ X <;> simp [hi]
    omega

variable [Fintype I]

def kontakte (t : ℕ) (w : I → ℕ) := univ.filter fun i => t ≤ w i

/-- Nach einer Rückmeldung bildet Schwelle eins das Muster ab,
Schwelle zwei erst nach der zweiten identischen Rückmeldung. -/
theorem leitung (X : Finset I) (n t : ℕ) (ht : 1 ≤ t ∧ t ≤ 4) :
    kontakte t (wiederholt X n) = if t ≤ n then X else ∅ := by
  ext i
  simp only [kontakte, mem_filter, mem_univ, true_and, staerke]
  by_cases hn : t ≤ n <;> by_cases hi : i ∈ X <;> simp [hn, hi] <;> omega

/-- Nach mindestens drei gleichen Rückmeldungen überstehen deren
Kontakte auch bei Schwelle zwei einen abweichenden Übergang.
Neu hinzugekommene Kontakte erreichen dabei nur Stärke eins. -/
theorem wechsel (X Y : Finset I) (n : ℕ) (hn : 3 ≤ n) :
    let w := lernen Y true (wiederholt X n)
    kontakte 1 w = X ∪ Y ∧ kontakte 2 w = X := by
  constructor <;> ext i <;>
    simp only [kontakte, mem_filter, mem_univ, true_and, lernen, staerke, mem_union] <;>
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx, hy] <;> omega

/-- H135 C. Die Kopien in 40, 61, 62 und 63 sahen das Muster L.
Bei 64 wurde in der Aufnahme Y gelernt. Im zeitlich korrigierten
Vergleich wird dieselbe Kopie mit L gepaart und der folgende
Bildwechsel erhält gemäß ohne_kopie kein weiteres Update. -/
theorem l_gekoppelt (L Y : Finset I) (hl : L.card = 78) (hy : Y.card = 153)
    (hi : (Y ∩ L).card = 56) :
    let alt := lernen Y true (wiederholt L 4)
    let neu := lernen L true (wiederholt L 4)
    (Y \ L).card = 97 ∧ (kontakte 1 alt).card = 175 ∧
      antrieb (kontakte 1 alt) L = -1474 ∧ antrieb (kontakte 2 alt) L = 78 ∧
      antrieb (kontakte 1 neu) L = 78 ∧ antrieb (kontakte 2 neu) L = 78 := by
  have extra : (Y \ L).card = 97 := by
    have := card_inter_add_card_sdiff Y L
    omega
  have total : (L ∪ Y).card = 175 := by
    have := card_union_add_card_inter L Y
    rw [inter_comm L Y] at this
    omega
  obtain ⟨alt₁, alt₂⟩ := wechsel L Y 4 (by decide)
  obtain ⟨neu₁, neu₂⟩ := wechsel L L 4 (by decide)
  have d := vollstaendig L Y
  rw [hl, extra] at d
  simp [alt₁, alt₂, neu₁, neu₂, total, extra, d, show antrieb L L = 78 by simp [antrieb, hl]]

/-- H135 M. Die einzige Kopie mit L traf in Fenster 168 ein.
Schwelle zwei unterdrückt hier die zuvor überschwellige Antwort. -/
theorem l_stumm (L : Finset I) (hl : L.card = 78) :
    antrieb (kontakte 1 (wiederholt L 1)) L = 78 ∧
    antrieb (kontakte 2 (wiederholt L 1)) L = -1170 := by
  rw [leitung L 1 1 (by decide), leitung L 1 2 (by decide)]
  norm_num [antrieb, Finset.symmDiff_def, hl]

end Research.BoundaryFeedback
