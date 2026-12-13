import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff

/-!
H191 und H192. Lokaler Musterantrieb und Restladung einer einzelnen
Motorleitung. Die Rechnung endet bei der Ladung am ersten freien Takt.
Weitere Eingänge, Membranspannungen, Motorimpulse und Tastenauswahl
werden hier nicht modelliert.
-/
namespace Research.SequenceTail

section Muster
open scoped symmDiff

abbrev Muster := Finset (Fin 1024)

/-- C enthält die leitenden Kontakte, X die aktiven Änderungsmuster.
Die Kopie bezieht sich nur auf die eigene Taste dieser Bahn. -/
def antrieb (C X : Muster) (kopie : Bool) : ℤ :=
  (X.card : ℤ) - 16 * ((C ∆ X).card : ℤ) - (if kopie then 128 else 0)

theorem wiederholung (C D X Y : Muster) (hc : C = D) (hx : X = Y) :
    antrieb D Y false = antrieb C X false ∧
      antrieb D Y true = antrieb C X false - 128 := by
  simp [antrieb, hc, hx]

/-- Exakt in diesem Bereich entfällt ein vorher möglicher lokaler
Impuls. Bei 136 bleiben trotz Kopie noch die benötigten acht Einheiten. -/
theorem hemmung (C X : Muster) :
    (8 ≤ antrieb C X false ∧ antrieb C X true < 8) ↔
      8 ≤ antrieb C X false ∧ antrieb C X false ≤ 135 := by
  rw [(wiederholung C C X X rfl rfl).2]
  omega

end Muster

inductive Rate where
  | schnell
  | langsam

open Rate

def faktor : Rate → Nat
  | schnell => 56
  | langsam => 63

def Q : Nat := 65536

/-- Die erste Komponente wird jetzt benutzt, die zweite beim nächsten
Takt. Die Kopie löscht die vorige Ladung schon vor der Benutzung. -/
def takt (r : Rate) (e : Nat) (kopie impuls : Bool) : Nat × Nat :=
  let jetzt := if kopie then 0 else e
  (jetzt, if impuls then Q else jetzt * faktor r / 64)

theorem loeschen (r : Rate) (e : Nat) :
    takt r e true false = (0,0) ∧ takt r e true true = (0,Q) := by
  simp [takt]

def rest (r : Rate) (e : Nat) : Nat → Nat
  | 0 => e
  | n+1 => rest r e n * faktor r / 64

/-- Nur in Takt null können Kopie und lokaler Impuls eintreffen. -/
def fenster (r : Rate) (e : Nat) (kopie impuls : Bool) :=
  rest r (takt r e kopie impuls).2 31

theorem fortsetzen (r : Rate) (e t n : Nat) :
    rest r (rest r e t) n = rest r e (t+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rest, ih, Nat.add_succ, rest]

theorem ruhig (r : Rate) (e : Nat) :
    fenster r e false false = rest r e 32 := fortsetzen r e 1 31

/-- In diesem Antriebsbereich verhindert die Kopie das erneute Laden.
Damit bleibt auch am Ende des Fensters keine Ladung übrig. -/
theorem kopiert (r : Rate) (e : Nat) (C X : Muster)
    (h : 8 ≤ antrieb C X false ∧ antrieb C X false ≤ 135) :
    fenster r e true (decide (8 ≤ antrieb C X true)) = 0 := by
  have hl := ((hemmung C X).mpr h).2
  rw [decide_eq_false (not_le_of_gt hl), fenster, (loeschen r e).1]
  cases r <;> decide +kernel

/-- Zwei Eingaben in den Fenstern 0 und 1, zwei Löschungen in 2 und 3.
Im Fenster 1 feuert nur die erste Bahn, im Fenster 2 nur die zweite.
In Fenster 3 feuert keine der beiden. Es gibt keine eigene Kopie.
Nach dem Laden in Takt null bleiben 31 Abklingtakte im selben Fenster. -/
def erste (a b c : Rate) := rest c (rest b (rest a Q 31) 32) 32
def zweite (b c : Rate) := rest c (rest b Q 31) 32

theorem freigabe (a b c d e frei₁ frei₂ : Rate) (alt₁ alt₂ : Nat) (neu₁ neu₂ : Bool) :
    let eins := fenster c (fenster b (fenster a alt₁ false true) false false) false false
    let zwei := fenster e (fenster d alt₂ false true) false false
    (takt frei₁ eins false neu₁).1 = erste a b c ∧
      (takt frei₂ zwei false neu₂).1 = zweite d e := by
  simp only [ruhig]
  exact ⟨rfl, rfl⟩

/-- Die beiden Ereignisse liegen 96 und 64 Takte vor der Freigabe.
Im Ereignistakt selbst wird geladen. -/
theorem dauer (r : Rate) :
    erste r r r = rest r Q 95 ∧ zweite r r = rest r Q 63 := by
  simp only [erste, zweite, fortsetzen, and_self]

theorem extrema (a b c : Rate) :
    erste schnell schnell schnell = 0 ∧ erste langsam langsam langsam = 14656 ∧
    erste a b c ≤ 14656 ∧ zweite schnell schnell = 11 ∧ zweite langsam langsam = 24279 ∧
    11 ≤ zweite b c ∧ zweite b c ≤ 24279 := by
  cases a <;> cases b <;> cases c <;> decide +kernel

def zaehle : Rate → Nat
  | schnell => 0
  | langsam => 1

/-- Vollständiger Vergleich der 32 Ratenkombinationen. Die ältere
Ladung ist genau dann größer, wenn ihre Bahn mindestens zwei langsame
Fenster mehr hat. Kein Gleichstand ist möglich. -/
theorem rang (a b c d e : Rate) :
    (zweite d e < erste a b c ↔ zaehle d + zaehle e + 2 ≤ zaehle a + zaehle b + zaehle c) ∧
      erste a b c ≠ zweite d e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

/-- Gleiche Raten in den beiden gemeinsamen Fenstern genügen schon
für die stärkere Restladung der jüngeren Bahn. -/
theorem gemeinsam (a b c : Rate) : erste a b c < zweite b c := by
  obtain ⟨h, hn⟩ := rang a b c b c
  have : zaehle a ≤ 1 := by cases a <;> decide
  omega

theorem umkehr :
    erste schnell langsam langsam = 360 ∧ zweite schnell schnell = 11 ∧
      zweite schnell schnell < erste schnell langsam langsam := by
  decide +kernel

/-- Feuert dieselbe Zelle erneut in Fenster 2, überschreibt sie die
erste Speicherung für die Folgezeit. Im Takt des zweiten Impulses
selbst kann die ältere Ladung noch übertragen werden. -/
theorem ueberschreiben (a b c : Rate) (alt : Nat) :
    let vor := fenster a alt false true
    (takt b vor false true).1 = vor ∧ (takt b vor false true).2 = Q ∧
      fenster c (fenster b vor false true) false false = zweite b c := by
  simp only [ruhig]
  exact ⟨rfl, rfl, rfl⟩

end Research.SequenceTail
