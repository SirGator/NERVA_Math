import Mathlib

/-!
H235. Die Toleranz t ist eine natürliche Zahl. n ist die Anzahl
vertrauter Bildcodes, v die Zahl der davon an der jeweiligen Bahn
erregend wirkenden Codes. Bei der Auslese ist daher v ≤ n.
Eine Bahn feuert bei positiver Erregung und höchstens t übrigen
vertrauten Codes. Die Messwerte bleiben beim Variieren von t fest.

Die Untersuchung betrifft allein diese Bildvorhersage vor der
Verknüpfung mit anderen Relais, Ruhevorhersage und Motorintegration.
-/
namespace Research.PredictionMargins
open Finset

def feuert (n v t : ℕ) := 0 < v ∧ n - v ≤ t

theorem keine_erregung (n t : ℕ) : ¬ feuert n 0 t := by simp [feuert]

theorem paar (n v w t : ℕ) (hv : 0 < v) (hw : 0 < w) :
    (feuert n v t ∧ ¬ feuert n w t) ↔ n - v ≤ t ∧ t < n - w := by
  simp only [feuert,hv,hw,true_and,not_le]

theorem gleichstand (n v w : ℕ) (hv : 0 < v) (hw : 0 < w) (h : n-v = n-w) :
    ¬ ∃ t, feuert n v t ∧ ¬ feuert n w t := by
  simp only [paar n v w _ hv hw]
  omega

section Bahnen

variable {I : Type}

def einzig (n : ℕ) (v : I → ℕ) (ziel : I) (t : ℕ) :=
  feuert n (v ziel) t ∧ ∀ j, j ≠ ziel → ¬ feuert n (v j) t

/-- Nur eine positiv erregte Gegenbahn begrenzt die Toleranz
nach oben. Fehlt jede solche Bahn, gilt nur die Untergrenze. -/
theorem grenzen (n : ℕ) (v : I → ℕ) (ziel : I) (t : ℕ) :
    einzig n v ziel t ↔
      0 < v ziel ∧ n - v ziel ≤ t ∧
        ∀ j, j ≠ ziel → 0 < v j → t < n - v j := by
  simp only [einzig,feuert,not_and,not_le,and_assoc]

/-- Eine beliebige Anzahl konkurrierender Bahnen. Die kleinste
für das Ziel zulässige Toleranz genügt bereits, sofern überhaupt
eine einzige richtige Vorhersage erreichbar ist. -/
theorem kleinste (n : ℕ) (v : I → ℕ) (ziel : I) :
    (∃ t, einzig n v ziel t) ↔ einzig n v ziel (n - v ziel) := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨ha,hb,hc⟩ := (grenzen n v ziel t).mp ht
    exact (grenzen _ _ _ _).mpr ⟨ha,le_rfl,fun j hj h => hb.trans_lt (hc j hj h)⟩
  · exact fun h => ⟨_,h⟩

theorem vorsprung (n : ℕ) (v : I → ℕ) (ziel : I) (h : ∀ i, v i ≤ n) :
    (∃ t, einzig n v ziel t) ↔
      0 < v ziel ∧ ∀ j, j ≠ ziel → v j < v ziel := by
  rw [kleinste,grenzen]
  have vz := h ziel
  constructor
  · rintro ⟨hz,_,hb⟩
    refine ⟨hz,?_⟩
    intro j hj
    have := hb j hj
    omega
  · rintro ⟨hz,hb⟩
    refine ⟨hz,le_rfl,?_⟩
    intro j hj _
    have := hb j hj
    omega

end Bahnen

section Serie

variable {F : Type} [Fintype F]

/-- d enthält je Fall den Zielabstand, c den Abstand der nächsten
positiv erregten Konkurrenz. Bei mehreren positiven Bahnen ist
die kleinste dieser Obergrenzen maßgeblich. -/
def passt (d c : F → ℕ) (t : ℕ) := ∀ i, d i ≤ t ∧ t < c i

def unten (d : F → ℕ) := univ.sup d

variable [Nonempty F]

def oben (c : F → ℕ) := univ.inf' univ_nonempty c

theorem intervall (d c : F → ℕ) (t : ℕ) :
    passt d c t ↔ unten d ≤ t ∧ t < oben c := by
  simp [passt,unten,oben,Finset.sup_le_iff,Finset.lt_inf'_iff,forall_and]

theorem gemeinsam (d c : F → ℕ) :
    (∃ t, passt d c t) ↔ unten d < oben c := by
  simp only [intervall]
  exact ⟨fun ⟨_,h,k⟩ => h.trans_lt k,fun h => ⟨unten d,le_rfl,h⟩⟩

/-- Die Obergrenze ist ausgeschlossen. Schon Berührung am
gemeinsamen Rand lässt keine ganzzahlige Toleranz übrig. -/
theorem anzahl (d c : F → ℕ) :
    (∀ t, t ∈ Ico (unten d) (oben c) ↔ passt d c t) ∧
      (Ico (unten d) (oben c)).card = oben c - unten d := by
  simp [intervall]

omit [Nonempty F] in
/-- Bei beliebig vielen Gegenbahnen kann es auch Fälle ohne eine
positiv erregte Alternative geben. Ohne künstlichen Grenzwert
genügt der folgende Vergleich über alle Ziele und alle Fälle. -/
theorem alle {I : Type} (n : F → ℕ) (v : F → I → ℕ) (ziel : F → I) :
    (∃ t, ∀ i, einzig (n i) (v i) (ziel i) t) ↔
      (∀ i, 0 < v i (ziel i)) ∧
      ∀ i j, j ≠ ziel i → 0 < v i j →
        unten (fun a => n a - v a (ziel a)) < n i - v i j := by
  simp only [grenzen]
  constructor
  · rintro ⟨t,h⟩
    have e : unten (fun a => n a - v a (ziel a)) ≤ t :=
      Finset.sup_le fun i _ => (h i).2.1
    exact ⟨fun i => (h i).1,fun i j hj hv => e.trans_lt ((h i).2.2 j hj hv)⟩
  · rintro ⟨ha,hb⟩
    refine ⟨unten (fun a => n a - v a (ziel a)),fun i => ⟨ha i,?_,hb i⟩⟩
    exact le_sup (f := fun a => n a - v a (ziel a)) (mem_univ i)

end Serie

section Diagnose

/-- Rechenbeispiel mit zwei einzeln trennbaren Fällen. Der erste
lässt 4 bis 9 zu, der zweite 10 bis 19. -/
theorem getrennte_intervalle :
    let d := fun i : Bool => if i then 10 else 4
    let c := fun i : Bool => if i then 20 else 10
    (∀ i, ∃ t, d i ≤ t ∧ t < c i) ∧ ¬ ∃ t, passt d c t := by
  constructor
  · intro i
    cases i
    · exact ⟨4,by decide⟩
    · exact ⟨10,by decide⟩
  · rintro ⟨t,h⟩
    exact (h false).2.not_ge (h true).1

inductive Start where
  | l | p
  deriving DecidableEq

open Start

/-- Die Abstände werden in der Reihenfolge l, p angegeben. Beide
Bahnen werden als positiv erregt vorausgesetzt. Für die Bedingung
über alle 29 Bahnen dürfen zusätzlich keine weiteren Antworten
feuern. Die Zahlen sind Eingaben der Diagnose aus Fenster 9.
Lean prüft ihre Konsequenzen, nicht die Gewinnung aus den Bildern. -/
def einzeln (dl dp : ℕ) (ziel : Start) (t : ℕ) :=
  match ziel with
  | l => dl ≤ t ∧ t < dp
  | p => dp ≤ t ∧ t < dl

theorem zwei_bahnen (n vl vp t : ℕ) (hl : 0 < vl) (hp : 0 < vp) :
    (einzeln (n-vl) (n-vp) l t ↔ feuert n vl t ∧ ¬ feuert n vp t) ∧
    (einzeln (n-vl) (n-vp) p t ↔ feuert n vp t ∧ ¬ feuert n vl t) :=
  ⟨(paar n vl vp t hl hp).symm,(paar n vp vl t hp hl).symm⟩

theorem notwendig {I : Type} (n t : ℕ) (v : I → ℕ) (i j : I)
    (h : i ≠ j) (hi : 0 < v i) (hj : 0 < v j) :
    (einzig n v i t → einzeln (n-v i) (n-v j) l t) ∧
    (einzig n v j t → einzeln (n-v i) (n-v j) p t) := by
  obtain ⟨hl,hp⟩ := zwei_bahnen n _ _ t hi hj
  exact ⟨fun a => hl.mpr ⟨a.1,a.2 j h.symm⟩,fun a => hp.mpr ⟨a.1,a.2 i h⟩⟩

/-- Bei H234 Nr. 28 und H231 Nr. 22 erreicht p die Schwelle
früher als das geforderte l. Bei H234 Nr. 32 sind beide gleichauf.
Das Intervall für H234 Nr. 31 gilt zunächst nur gegenüber l. -/
theorem faelle (t : ℕ) :
    ¬ einzeln 336 21 l t ∧
    (einzeln 376 10 p t ↔ 10 ≤ t ∧ t ≤ 375) ∧
    ¬ einzeln 4 4 l t ∧ ¬ einzeln 4 4 p t ∧
    ¬ einzeln 15 8 l t := by
  unfold einzeln
  omega

def aktiv (dl dp t : ℕ) := (decide (dl ≤ t),decide (dp ≤ t))

theorem muster (dl dp t : ℕ) :
    (einzeln dl dp l t ↔ aktiv dl dp t = (true,false)) ∧
    (einzeln dl dp p t ↔ aktiv dl dp t = (false,true)) := by
  simp [einzeln,aktiv, and_comm]

/-- Der bisherige Wert 8 verfehlt in H234 Nr. 28 und Nr. 31
beide unteren Grenzen. In Nr. 32 erreichen beide sie. In H231
Nr. 22 erreicht nur p die Grenze. -/
theorem bisher :
    aktiv 336 21 8 = (false,false) ∧ aktiv 376 10 8 = (false,false) ∧
    aktiv 4 4 8 = (true,true) ∧ aktiv 15 8 8 = (false,true) := by
  decide

end Diagnose
end Research.PredictionMargins
