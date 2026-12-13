import Mathlib

/-!
H244. Eine gemeinsame Toleranz für zwei Mengenvergleiche je Bahn.
Für jede Auswertung bleiben das Bild und die gelernten Kontakte fest.
Eine gewünschte Reaktion oder das Ausbleiben aller Reaktionen wird
erst bei der externen Prüfung angegeben. Die Regel kennt kein Ziel.
In H244 umfasst die Menge der betrachteten Bahnen die erregenden
Ausgänge. Der neue Ruheweg bleibt bei Toleranz null. Auch die zeitliche
Hemmung und die alte Bildruhe gehen getrennt in den Motorstrom ein.
-/
namespace Research.GatedTolerance
open Finset

structure Befund where
  erregung : ℕ
  zaehler : ℕ
  fremd : ℕ
  fehlt : ℕ

def bereit (b : Befund) := 0 < b.erregung ∧ b.zaehler = 2
def abstand (b : Befund) := max b.fremd b.fehlt
def feuert (b : Befund) (t : ℕ) := bereit b ∧ b.fremd ≤ t ∧ b.fehlt ≤ t

theorem schwelle (b : Befund) (t : ℕ) :
    feuert b t ↔ bereit b ∧ abstand b ≤ t := by
  simp [feuert,abstand]

section Bild

variable {I : Type} [DecidableEq I]

/-- V sind die aktuell sichtbaren vertrauten Muster, X alle sichtbaren.
C bezeichnet die mit dieser Bahn bestätigten Muster, P die Schnittmenge
der Vorbilder. Der Beobachtungszähler n sättigt bei zwei. -/
def messung (V X C P : Finset I) (n : ℕ) : Befund :=
  ⟨(V ∩ C).card, min 2 n, (V \ C).card, (P \ X).card⟩

theorem rest (V X C P : Finset I) (n : ℕ) :
    (messung V X C P n).fremd = V.card - (messung V X C P n).erregung := by
  have h := card_sdiff_add_card_inter V C
  simp only [messung]
  omega

theorem exakt (V X C P : Finset I) (n : ℕ) :
    feuert (messung V X C P n) 0 ↔
      V.Nonempty ∧ 2 ≤ n ∧ V ⊆ C ∧ P ⊆ X := by
  simp only [feuert, bereit, messung, card_pos, Nat.le_zero, card_eq_zero,
    sdiff_eq_empty_iff_subset]
  constructor
  · rintro ⟨⟨⟨x,hx⟩,hn⟩,hc,hp⟩
    exact ⟨⟨x,(mem_inter.mp hx).1⟩,by omega,hc,hp⟩
  · rintro ⟨⟨x,hx⟩,hn,hc,hp⟩
    exact ⟨⟨⟨x,mem_inter.mpr ⟨hx,hc hx⟩⟩,by omega⟩,hc,hp⟩

end Bild

section Serie

variable {F K : Type} (m : F → K → Befund) (ziel : F → Option K)

/-- Ein Ziel pro Eingabe. Bei none darf keine betrachtete Bahn feuern. -/
def passt (t : ℕ) := ∀ i j, feuert (m i j) t ↔ ziel i = some j

def moeglich := ∀ i j, ziel i = some j → bereit (m i j)

theorem stille (i : F) (t : ℕ) (h : ziel i = none) :
    (∀ j, feuert (m i j) t ↔ ziel i = some j) ↔
      ∀ j, bereit (m i j) → t < abstand (m i j) := by
  simp [h, schwelle, not_and]

variable [Fintype F] [Fintype K] [DecidableEq K]

/-- Bei leerer Zielmenge ist die untere Grenze null. -/
def unten :=
  (univ.filter fun p : F × K => ziel p.1 = some p.2).sup fun p => abstand (m p.1 p.2)

/-- Bei einem gewünschten Schweigen zählen alle bereiten Bahnen als
Konkurrenz. Unbestätigte und unerregte Bahnen liefern keine Obergrenze. -/
def grenzen : Finset ℕ :=
  (univ.filter fun p : F × K => ziel p.1 ≠ some p.2 ∧
    0 < (m p.1 p.2).erregung ∧ (m p.1 p.2).zaehler = 2).image fun p => abstand (m p.1 p.2)

theorem untergrenze (t : ℕ) :
    unten m ziel ≤ t ↔ ∀ i j, ziel i = some j → abstand (m i j) ≤ t := by
  simp [unten, Finset.sup_le_iff]

theorem obergrenzen (t : ℕ) :
    (∀ d ∈ grenzen m ziel, t < d) ↔
      ∀ i j, ziel i ≠ some j → bereit (m i j) → t < abstand (m i j) := by
  simp [grenzen, bereit]
  constructor
  · intro h i j hz he hb
    exact h _ i j hz he hb rfl
  · rintro h _ i j hz he hb rfl
    exact h i j hz he hb

/-- Der linke Rand ist eingeschlossen. Die erste bereite Gegenbahn
schließt bereits ihren eigenen Schwellwert aus. -/
theorem intervall (t : ℕ) :
    passt m ziel t ↔ moeglich m ziel ∧ unten m ziel ≤ t ∧ ∀ d ∈ grenzen m ziel, t < d := by
  rw [untergrenze, obergrenzen]
  simp only [passt, schwelle]
  constructor
  · intro h
    refine ⟨fun i j hz => ((h i j).mpr hz).1, fun i j hz => ((h i j).mpr hz).2, ?_⟩
    exact fun i j hn hb => lt_of_not_ge fun hd => hn ((h i j).mp ⟨hb,hd⟩)
  · rintro ⟨hb,hu,ho⟩ i j
    exact ⟨fun ⟨ha,hd⟩ => by
      by_contra hn
      exact (ho i j hn ha).not_ge hd, fun hz => ⟨hb i j hz,hu i j hz⟩⟩

theorem ohne_konkurrenz (h : grenzen m ziel = ∅) (t : ℕ) :
    passt m ziel t ↔ moeglich m ziel ∧ unten m ziel ≤ t := by
  simp [intervall,h]

theorem mit_konkurrenz (h : (grenzen m ziel).Nonempty) (t : ℕ) :
    passt m ziel t ↔ moeglich m ziel ∧ t ∈ Ico (unten m ziel) ((grenzen m ziel).min' h) := by
  rw [intervall,mem_Ico]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun alle => alle _ (min'_mem _ h), fun lt d hd => lt.trans_le (min'_le _ d hd)⟩

/-- Eine Toleranz genügt für alle Fälle genau dann, wenn bereits
der kleinste alle gewünschten Abstände abdeckende Wert genügt. -/
theorem kleinste : (∃ t, passt m ziel t) ↔ passt m ziel (unten m ziel) := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨hb,hu,ho⟩ := (intervall m ziel t).mp ht
    exact (intervall _ _ _).mpr ⟨hb,le_rfl,fun d hd => hu.trans_lt (ho d hd)⟩
  · exact fun h => ⟨_,h⟩

theorem gemeinsam : (∃ t, passt m ziel t) ↔ moeglich m ziel ∧
    ∀ i j, ziel i ≠ some j → bereit (m i j) → unten m ziel < abstand (m i j) := by
  rw [kleinste,intervall,obergrenzen]
  simp

omit [Fintype F] [Fintype K] [DecidableEq K] in
/-- In H244 werden für das D von Dfern neun fehlende Pflichtmuster
angegeben. Dies ist eine Messannahme. Der zweite Vergleich allein
schließt dann die Werte null und acht aus. Neun ist nur eine
Untergrenze, auch wenn keine andere Bahn bereit sein sollte. -/
theorem neun (i : F) (j : K) (hz : ziel i = some j) (hf : (m i j).fehlt = 9) :
    (∀ t, passt m ziel t → 9 ≤ t) ∧ ¬ passt m ziel 0 ∧ ¬ passt m ziel 8 := by
  have nötig (t : ℕ) (ht : passt m ziel t) : 9 ≤ t := hf ▸ ((ht i j).mpr hz).2.2
  exact ⟨nötig, fun h => Nat.not_le.mpr (by decide : 0 < 9) (nötig 0 h),
    fun h => Nat.not_le.mpr (by decide : 8 < 9) (nötig 8 h)⟩

end Serie

section Grenzen

/-- Ein Rechenbeispiel. Die gewünschte Antwort braucht acht fehlende
Muster Toleranz. Am schweigenden Beispiel erreicht die ungewollte
Antwort denselben Abstand durch acht fremde Muster. -/
theorem beruehrung :
    let m : Bool → Unit → Befund := fun i _ =>
      if i then ⟨1,2,0,8⟩ else ⟨1,2,8,0⟩
    let z : Bool → Option Unit := fun i => if i then some () else none
    feuert (m true ()) 8 ∧ ¬ feuert (m false ()) 0 ∧ ¬ ∃ t, passt m z t := by
  dsimp only
  refine ⟨by simp [feuert,bereit],by simp [feuert,bereit],?_⟩
  rintro ⟨t,h⟩
  have an := (h true ()).mpr rfl
  have aus := (h false ()).mp
  simp [feuert, bereit] at an aus
  omega

/-- Der äußere Eingang aus H220 in Einheiten von 1/160. Die Erregung
eines Relais und der Hemmstrom betragen beide 104 Einheiten. Das
Vorzeichen allein modelliert keine Membran und keine Impulsfolge. -/
def strom (kern : ℕ) (relais bildruhe weitereRuhe : Bool) : ℤ :=
  3 * kern + (if relais then 104 else 0) - (if bildruhe || weitereRuhe then 104 else 0)

theorem entkopplung (kern : ℕ) (relais : Bool) :
    strom kern relais false true = strom kern relais true true ∧
    strom kern relais false false = strom kern relais true false + 104 := by
  simp [strom]

def impuls (b : Befund) (t : ℕ) (ruhe : Bool) :=
  ∃ signal : Bool, (signal = true ↔ feuert b t) ∧ 0 < strom 0 signal ruhe false

/-- Gegenmodell zur Folgerung auf die Motorwahl. Ein vereinfachter
Empfänger reagiert nur auf positiven Nettostrom. Bei Null Kernankünften
bleibt er trotz eindeutiger richtiger Vorhersage stumm, wenn gleichzeitig
die separate Bildruhe wirkt. Das ist keine Aussage über gemessene Tasten. -/
theorem blockiert (t : ℕ) :
    let m : Unit → Bool → Befund := fun _ j => if j then ⟨1,2,0,0⟩ else ⟨0,2,0,0⟩
    passt m (fun _ => some true) t ∧
      (∀ j, ¬ impuls (m () j) t true) ∧ impuls (m () true) t false := by
  refine ⟨?_,?_,⟨true,by simp [feuert,bereit],by decide⟩⟩
  · intro i j
    cases j <;> simp [feuert,bereit]
  · rintro j ⟨signal,_,h⟩
    cases signal <;> simp [strom] at h

end Grenzen
end Research.GatedTolerance
