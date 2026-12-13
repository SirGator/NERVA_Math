import Mathlib

/-!
H239. Die sichtbare Frage 34 bleibt gleich. Die erste Position
in der Ordnerliste erfordert je nach Quelle eine andere neue
Einzelantwort. Im ersten Teil zählt jedes richtige Zeichen einmal.
Im zweiten Teil wird nur die räumliche Vorhersage untersucht.
Die Erregung einer einzelnen Bahn garantiert keine Motorwahl.
-/
namespace Research.VisibleSource
open Finset

abbrev Buchstabe := Fin 4

section Klassen

variable {F X : Type}

def richtig (D : Finset F) (soll : F → Buchstabe) (bild : F → X)
    (wahl : X → Option Buchstabe) :=
  D.filter fun i => wahl (bild i) = some (soll i)

/-- Für eine Äquivalenzklasse vollständiger Beobachtungen ist
die größte Häufigkeit eines Sollzeichens die scharfe Obergrenze.
Eine Klasse kann mehrere Endungen mit gleichem Sollzeichen enthalten. -/
def maximum (D : Finset F) (soll : F → Buchstabe) :=
  univ.sup fun z => (D.filter fun i => soll i = z).card

theorem klasse (D : Finset F) (soll : F → Buchstabe) (bild : F → X)
    (wahl : X → Option Buchstabe) (x : X) (h : ∀ i ∈ D, bild i = x) :
    (richtig D soll bild wahl).card ≤ maximum D soll := by
  cases hw : wahl x with
  | none =>
    have leer : richtig D soll bild wahl = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi
      simp [h i hi,hw]
    simp [leer]
  | some z =>
    have sub : richtig D soll bild wahl ⊆ D.filter (fun i => soll i = z) := by
      intro i hi
      obtain ⟨hd,ha⟩ := mem_filter.mp hi
      rw [h i hd,hw] at ha
      exact mem_filter.mpr ⟨hd,(Option.some.inj ha).symm⟩
    exact (card_le_card sub).trans
      (le_sup (f := fun b => (D.filter fun i => soll i = b).card) (mem_univ z))

theorem scharf (D : Finset F) (soll : F → Buchstabe) (bild : F → X) :
    ∃ wahl : X → Option Buchstabe, (richtig D soll bild wahl).card = maximum D soll := by
  obtain ⟨z,_,he⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun z => (D.filter fun i => soll i = z).card)
  refine ⟨fun _ => some z,?_⟩
  rw [maximum,he]
  simp [richtig,eq_comm]

/-- Gleicher Startzustand einschließlich aller gespeicherten
Information und Zufallszustände. Als bild kann hier auch die
gesamte Beobachtungsfolge bis zur Abgabe dienen. Der Leser darf
nur von dieser Größe abhängen. -/
theorem klassenbilanz [DecidableEq X] (D : Finset F) (soll : F → Buchstabe)
    (bild : F → X) (wahl : X → Option Buchstabe) :
    (richtig D soll bild wahl).card ≤
      ∑ x ∈ D.image bild, maximum (D.filter fun i => bild i = x) soll := by
  have abdeckung : ((richtig D soll bild wahl : Finset F) : Set F).MapsTo bild (D.image bild) :=
    fun _ hi => mem_image_of_mem bild (mem_filter.mp hi).1
  rw [card_eq_sum_card_fiberwise abdeckung]
  apply sum_le_sum
  intro x _
  have eq : (richtig D soll bild wahl).filter (fun i => bild i = x) =
      richtig (D.filter fun i => bild i = x) soll bild wahl := by
    ext i
    simp [richtig,and_assoc,and_comm]
  rw [eq]
  exact klasse _ soll bild wahl x (fun _ hi => (mem_filter.mp hi).2)

/-- Für eine feste Endung unterscheiden sich die vier Sollzeichen.
Bei ununterscheidbaren Quellen genügt auch vollständiges Wissen
über die Endung nur für höchstens einen Treffer. -/
theorem ein_von_vier (bild : Buchstabe → X) (wahl : X → Option Buchstabe)
    (x : X) (h : ∀ i, bild i = x) :
    (richtig univ id bild wahl).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  rw [h] at a b
  exact Option.some.inj (a.symm.trans b)

end Klassen

section Vorlage

/-- Abgleich ganzer Bildvorlagen. Das Beispiel prüft Gleichheit
mit gespeicherten Bildern, ohne einen Namensbestandteil auszulesen. -/
noncomputable def abgleich {X : Type} (vorlage : Buchstabe → X) (x : X) :
    Option Buchstabe := by
  classical
  exact if h : ∃ i, vorlage i = x then some (Classical.choose h) else none

theorem ohne_transfer {X : Type} (vorlage neu : Buchstabe → X)
    (eindeutig : Function.Injective vorlage) (anders : ∀ i j, vorlage i ≠ neu j) :
    (∀ i, abgleich vorlage (vorlage i) = some i) ∧
    (∀ i, abgleich vorlage (neu i) = none) := by
  constructor
  · intro i
    have h : ∃ j, vorlage j = vorlage i := ⟨i,rfl⟩
    rw [abgleich,dite_eq_left h,eindeutig (Classical.choose_spec h)]
  · intro i
    have h : ¬ ∃ j, vorlage j = neu i := fun ⟨j,hj⟩ => anders j i hj
    rw [abgleich,dite_eq_right h]

end Vorlage

section Lernen

/-- Ein Lehrpaar enthält die aktiven 8×8-Codes eines Blicks
und die optischen Antworten auf die nachfolgende Vorführung.
Die Zuordnung dieser Antworten zum gezeigten Buchstaben muss
am Versuch geprüft werden. Der Zähler liest kein Sollzeichen. -/
abbrev Lehrpaar (I K : Type) := Finset I × Finset K

variable {I K : Type} [DecidableEq I] [DecidableEq K]
variable (D : List (Lehrpaar I K))

def gesehen (j : I) := min 2 (D.countP fun e => decide (j ∈ e.1))

def kontakt (j : I) (k : K) :=
  min 2 (D.countP fun e => decide (j ∈ e.1 ∧ k ∈ e.2))

def vertraut (X : Finset I) := X.filter fun j => gesehen D j = 2
def positiv (X : Finset I) (k : K) :=
  (vertraut D X).filter fun j => kontakt D j k = 2

def abstand (X : Finset I) (k : K) :=
  (vertraut D X).card - (positiv D X k).card

def feuert (X : Finset I) (k : K) (t : ℕ) :=
  (positiv D X k).Nonempty ∧ abstand D X k ≤ t

def einzig (X : Finset I) (k : K) (t : ℕ) :=
  feuert D X k t ∧ ∀ l, l ≠ k → ¬ feuert D X l t

def gezeigt (X : Finset I) (k : K) :=
  2 ≤ D.countP (fun e => decide (e.1 = X ∧ e.2 = {k}))

theorem wiederholt (X : Finset I) (k : K) (h : gezeigt D X k) (j : I) (hj : j ∈ X) :
    gesehen D j = 2 ∧ kontakt D j k = 2 := by
  have hc : 2 ≤ D.countP (fun e => decide (j ∈ e.1 ∧ k ∈ e.2)) := by
    apply h.trans
    apply List.countP_mono_left
    intro e _ he
    obtain ⟨hb,hk⟩ := of_decide_eq_true he
    simp [hb,hk,hj]
  have hg : 2 ≤ D.countP (fun e => decide (j ∈ e.1)) := by
    apply hc.trans
    apply List.countP_mono_left
    intro e _ he
    exact decide_eq_true (of_decide_eq_true he).1
  exact ⟨min_eq_left hg,min_eq_left hc⟩

/-- Der Abstand zählt genau die vertrauten Merkmale ohne
bestätigten Kontakt zur jeweiligen Bahn. -/
theorem fehlend (Y : Finset I) (k : K) :
    abstand D Y k = ((vertraut D Y).filter fun j => kontakt D j k ≠ 2).card := by
  have sub : positiv D Y k ⊆ vertraut D Y := filter_subset _ _
  rw [abstand,← card_sdiff_of_subset sub]
  congr 1
  ext j
  by_cases h : j ∈ vertraut D Y <;> simp [positiv,h]

/-- X ist das zweimal vollständig gezeigte Muster. Y darf neue
Codes enthalten und Teile von X verlieren. Wenn mindestens ein
Code erhalten bleibt und alle vertrauten Codes von Y aus X
stammen, erreicht die richtige Vorhersage Abstand null. -/
theorem ziel (X Y : Finset I) (k : K) (h : gezeigt D X k)
    (erhalten : (X ∩ Y).Nonempty) (bekannt : vertraut D Y ⊆ X) :
    (positiv D Y k).Nonempty ∧ abstand D Y k = 0 := by
  have eq : positiv D Y k = vertraut D Y :=
    filter_eq_self.mpr fun j hj => (wiederholt D X k h j (bekannt hj)).2
  obtain ⟨j,hj⟩ := erhalten
  obtain ⟨hx,hy⟩ := mem_inter.mp hj
  rw [abstand,eq,Nat.sub_self]
  exact ⟨⟨j,mem_filter.mpr ⟨hy,(wiederholt D X k h j hx).1⟩⟩,rfl⟩

/-- Bei beliebiger Toleranz ist eine konkurrierende Bahn genau
dann ausgeschlossen, wenn sie gar keine Erregung erhält oder ihr
mehr als t vertraute Kontakte fehlen. -/
theorem transfer (X Y : Finset I) (k : K) (t : ℕ) (h : gezeigt D X k)
    (erhalten : (X ∩ Y).Nonempty) (bekannt : vertraut D Y ⊆ X) :
    einzig D Y k t ↔
      ∀ l, l ≠ k → (positiv D Y l = ∅ ∨ t < abstand D Y l) := by
  obtain ⟨he,h0⟩ := ziel D X Y k h erhalten bekannt
  have an : feuert D Y k t := ⟨he,by omega⟩
  rw [einzig,and_iff_right an]
  simp only [feuert,not_and_or,not_nonempty_iff_eq_empty,not_le]

/-- Bei Toleranz null genügt je Gegenbahn ein einziges erhaltenes
und vertrautes Merkmal, das an dieser Gegenbahn nicht bestätigt ist.
Je Bahn darf es ein anderes Merkmal sein. -/
theorem streng (X Y : Finset I) (k : K) (h : gezeigt D X k)
    (erhalten : (X ∩ Y).Nonempty) (bekannt : vertraut D Y ⊆ X)
    (trennt : ∀ l, l ≠ k → ∃ j ∈ vertraut D Y, kontakt D j l ≠ 2) :
    einzig D Y k 0 := by
  rw [transfer D X Y k 0 h erhalten bekannt]
  intro l hl
  obtain ⟨j,hj,he⟩ := trennt l hl
  right
  rw [fehlend,card_pos]
  exact ⟨j,mem_filter.mpr ⟨hj,he⟩⟩

/-- Auch bis zu t zusätzliche vertraute Codes außerhalb der
Vorlage sind zulässig, wenn jede Gegenbahn mehr als t Lücken
behält. Neue unvertraute Codes verbrauchen keine Toleranz. -/
theorem toleranz (X Y : Finset I) (k : K) (t : ℕ) (h : gezeigt D X k)
    (erhalten : (X ∩ Y).Nonempty) (extra : (vertraut D Y \ X).card ≤ t)
    (trennt : ∀ l, l ≠ k → t < abstand D Y l) : einzig D Y k t := by
  obtain ⟨j,hj⟩ := erhalten
  obtain ⟨hx,hy⟩ := mem_inter.mp hj
  obtain ⟨hg,hk⟩ := wiederholt D X k h j hx
  refine ⟨⟨⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hg⟩,hk⟩⟩,?_⟩,
    fun l hl hfeuer => (trennt l hl).not_ge hfeuer.2⟩
  rw [fehlend]
  apply le_trans _ extra
  apply card_le_card
  intro i hi
  obtain ⟨hv,hn⟩ := mem_filter.mp hi
  exact mem_sdiff.mpr ⟨hv,fun ha => hn (wiederholt D X k h i ha).2⟩

end Lernen

section Beispiel

/-- Zwei demonstrierte Klassen. Code 0 ist gemeinsam, 1 und 2
trennen die Klassen, 3 wurde nie gezeigt. Das Beispiel macht
keine Annahmen über die tatsächlich aufgenommenen Feldwerte. -/
def kurs : List (Lehrpaar ℕ Bool) :=
  [({0,1},{false}),({0,1},{false}),({0,2},{true}),({0,2},{true})]

theorem verlust :
    einzig kurs {0,1,3} false 0 ∧
    feuert kurs {0,1,3} true 1 ∧
    feuert kurs {0,3} false 0 ∧ feuert kurs {0,3} true 0 := by
  unfold einzig feuert
  decide +kernel

end Beispiel
end Research.VisibleSource
