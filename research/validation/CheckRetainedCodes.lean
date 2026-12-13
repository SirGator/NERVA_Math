import Mathlib

/-!
H224. K und R sind die im jeweiligen Vollbild vorhandenen
8×8-Muster mit beibehaltener bzw. gelöschter Terminalausgabe.
Jede Kennung steht genau einmal in ihrer Menge. Beide Bilder
treffen auf denselben Lernstand. Eine einzelne Auslese beschreibt
eine Vorhersagebahn mit Toleranz acht oder die reguläre Ruhezelle
mit Toleranz null. Deren Aktivierung kann die Motorik hemmen.
Die Rechnung bestimmt keine Tastenwahl.
-/
namespace Research.RetainedCodes
open Finset

variable {I : Type} [DecidableEq I]

theorem zerlegung (K R : Finset I) :
    K = (K ∩ R) ∪ (K \ R) ∧ R = (K ∩ R) ∪ (R \ K) ∧
    Disjoint (K ∩ R) (K \ R) ∧ Disjoint (K ∩ R) (R \ K) ∧
    Disjoint (K \ R) (R \ K) := by
  simp only [disjoint_left]
  constructor
  · ext i
    simp
  refine ⟨?_,?_,?_,?_⟩
  · ext i
    simp
    tauto
  all_goals
    intro i hi hj
    simp at hi hj
    tauto

/-- W kann die vertrauten, die erregenden oder die hemmenden
Kennungen einer beliebigen einzelnen Bahn enthalten. -/
def zahl (W X : Finset I) := (X ∩ W).card

theorem beitraege (W K R : Finset I) :
    zahl W K = zahl W (K ∩ R) + zahl W (K \ R) ∧
    zahl W R = zahl W (K ∩ R) + zahl W (R \ K) := by
  obtain ⟨hk,hr,dk,dr,_⟩ := zerlegung K R
  have teile (X C D : Finset I) (h : X = C ∪ D) (hd : Disjoint C D) :
      zahl W X = zahl W C + zahl W D := by
    unfold zahl
    rw [h, union_inter_distrib_right, card_union_of_disjoint]
    exact hd.mono (inter_subset_left) (inter_subset_left)
  exact ⟨teile _ _ _ hk dk,teile _ _ _ hr dr⟩

structure Bahn (I : Type) where
  vertraut : Finset I
  bestaetigt : Finset I

def positiv (b : Bahn I) := b.vertraut ∩ b.bestaetigt
def negativ (b : Bahn I) := b.vertraut \ b.bestaetigt

def antwort (b : Bahn I) (X : Finset I) (t : ℕ) :=
  0 < zahl (positiv b) X ∧ zahl (negativ b) X ≤ t

theorem vertraute (b : Bahn I) (X : Finset I) :
    zahl b.vertraut X = zahl (positiv b) X + zahl (negativ b) X := by
  have e := (beitraege X b.vertraut b.bestaetigt).1
  simpa only [zahl, positiv, negativ, inter_comm X] using e

theorem auslese (b : Bahn I) (X : Finset I) (t : ℕ) :
    antwort b X t ↔ 0 < zahl (positiv b) X ∧
      zahl b.vertraut X - zahl (positiv b) X ≤ t := by
  rw [vertraute, Nat.add_sub_cancel_left, antwort]

/-- Ausgehend von einer Antwort bei R kann der Wechsel zu K alle
Erregungen entfernen, die verbleibende Toleranz überschreiten oder
beides zugleich bewirken. Ein gemeinsames hemmendes Muster belastet
die Toleranz schon vor dem Vergleich der exklusiven Beiträge. -/
theorem ausfall (b : Bahn I) (K R : Finset I) (t : ℕ) (hr : antwort b R t) :
    ¬ antwort b K t ↔
      (zahl (positiv b) (K ∩ R) = 0 ∧ zahl (positiv b) (K \ R) = 0 ∧
        0 < zahl (positiv b) (R \ K)) ∨
      (t - zahl (negativ b) (K ∩ R) < zahl (negativ b) (K \ R) ∧
        zahl (negativ b) (R \ K) < zahl (negativ b) (K \ R)) := by
  obtain ⟨pk,pr⟩ := beitraege (positiv b) K R
  obtain ⟨nk,nr⟩ := beitraege (negativ b) K R
  unfold antwort at *
  omega

theorem gemeinsame_erregung (b : Bahn I) (K R : Finset I) (t : ℕ)
    (he : 0 < zahl (positiv b) (K ∩ R)) (hr : antwort b R t) :
    ¬ antwort b K t ↔ t - zahl (negativ b) (K ∩ R) < zahl (negativ b) (K \ R) := by
  rw [ausfall b K R t hr]
  have := (beitraege (negativ b) K R).2
  unfold antwort at hr
  omega

/-- Bei reiner Erweiterung der Mustermenge genügt eine Erregung
im kleinen Bild. Nur zusätzliche Hemmungen können die Antwort kosten.
Das Einblenden von Text kann aber auch bisherige Muster verdecken. -/
theorem erweiterung (b : Bahn I) (K R : Finset I) (t : ℕ)
    (h : R ⊆ K) (hr : antwort b R t) :
    ¬ antwort b K t ↔ t - zahl (negativ b) R < zahl (negativ b) (K \ R) := by
  have hg : K ∩ R = R := inter_eq_right.mpr h
  have e : 0 < zahl (positiv b) (K ∩ R) := by rw [hg]; exact hr.1
  rw [gemeinsame_erregung b K R t e hr, hg]

/-- Bei Toleranz null genügt in diesem Fall bereits ein einzelnes
zusätzliches vertrautes Muster ohne Bestätigung. -/
theorem ruhe (b : Bahn I) (K R : Finset I)
    (he : 0 < zahl (positiv b) (K ∩ R)) (hr : antwort b R 0) :
    ¬ antwort b K 0 ↔ 0 < zahl (negativ b) (K \ R) := by
  rw [gemeinsame_erregung b K R 0 he hr, Nat.zero_sub]

section Neuheit

/-- P ist das vorige Netzbild. Bei reiner Neuigkeit bleibt ein
exklusives Muster genau dann erhalten, wenn es auch dort fehlte. -/
theorem exklusiv (K R P : Finset I) :
    (K \ P) \ (R \ P) = (K \ R) \ P ∧
    (K \ P) ∩ (R \ P) = (K ∩ R) \ P := by
  constructor <;> ext i <;> simp <;> tauto

theorem zuvor (W K R P : Finset I) :
    zahl W (K \ R) = zahl W ((K \ R) ∩ P) + zahl W ((K \ P) \ (R \ P)) := by
  rw [(exklusiv K R P).1]
  exact (beitraege W (K \ R) P).1

/-- Das Entfernen alter Muster kann eine Antwort in beiden
Richtungen ändern. Es verringert auch die Erregung. -/
theorem nur_neu (b : Bahn I) (X P : Finset I) (t : ℕ) :
    antwort b (X \ P) t ↔
      zahl (positiv b) (X ∩ P) < zahl (positiv b) X ∧
      zahl (negativ b) X ≤ t + zahl (negativ b) (X ∩ P) := by
  have hp := (beitraege (positiv b) X P).1
  have hn := (beitraege (negativ b) X P).1
  unfold antwort
  omega

theorem wiederholung (b : Bahn I) (X P : Finset I) (t : ℕ) (h : X ⊆ P) :
    ¬ antwort b (X \ P) t := by
  rw [nur_neu, inter_eq_left.mpr h]
  simp

theorem gegenbeispiel (t : ℕ) :
    let b : Bahn Bool := ⟨{true},{true}⟩
    let X : Finset Bool := {true}
    antwort b X t ∧ ¬ antwort b (X \ X) t := by
  refine ⟨?_,wiederholung _ _ _ _ Subset.rfl⟩
  simp [antwort, positiv, negativ, zahl]

/-- In umgekehrter Richtung kann das Ausblenden voriger Merkmale
eine bisher fehlende Antwort erzeugen, falls nur die hemmenden
Merkmale alt waren. -/
theorem enthemmung :
    let b : Bahn Bool := ⟨{true,false},{true}⟩
    let X : Finset Bool := {true,false}
    ¬ antwort b X 0 ∧ antwort b (X \ {false}) 0 := by
  unfold antwort
  decide

end Neuheit

section Ortsbindung

/-- Bei ortsübergreifender Zusammenfassung kann eine Änderung im
betroffenen Bereich nur dann ein exklusives Muster erzeugen, wenn
es auch im gesamten unveränderten Bereich fehlt. C steht für die
Kennungen aller unveränderten Feldpositionen. -/
theorem pooling (C A B : Finset I) :
    (C ∪ A) \ (C ∪ B) = A \ (C ∪ B) := by
  ext i
  simp
  tauto

theorem verdeckt (C A B : Finset I) (ha : A ⊆ C) (hb : B ⊆ C)
    (b : Bahn I) (t : ℕ) :
    antwort b (C ∪ A) t ↔ antwort b (C ∪ B) t := by
  rw [union_eq_left.mpr ha, union_eq_left.mpr hb]

end Ortsbindung
end Research.RetainedCodes
