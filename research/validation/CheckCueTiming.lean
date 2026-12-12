import Std

/-!
H154. Zeitlicher Ablauf an einer einzelnen lokalen Verbindung.
Ein Fenster enthält 32 Takte zu je 10 ms. Takt 0 ist der Anfang der
Vorlage, Takt 32 der Beginn der ersten freien Entscheidung. Die Werte
sind ganzzahlige Ladungen vor der Umrechnung in einen Motorstrom.
Über das Membranpotential der LIF-Zelle und die Wahl über das gesamte
Fenster folgt aus der Gleichheit einer Ladung allein keine Aussage.
-/
namespace Research.CueTiming

inductive Rate where
  | schnell
  | langsam

open Rate

def k : Rate → Nat
  | schnell => 56
  | langsam => 63

def Q : Nat := 65536

/-- Erste Komponente ist die jetzt übertragene Ladung. Die zweite
Komponente wird erst im nächsten Takt verfügbar. -/
def takt (r : Rate) (e : Nat) (kopie neu : Bool) : Nat × Nat :=
  let an := if kopie then 0 else e
  (an, if neu then Q else k r * an / 64)

theorem jetzt (r s : Rate) (e : Nat) (kopie a b : Bool) :
    (takt r e kopie a).1 = (takt s e kopie b).1 := rfl

/-- Ein neuer Impuls überschreibt die frühere Ladung für den Folgetakt.
Im laufenden Takt können die beiden übertragenen Ladungen verschieden sein. -/
theorem neu_geladen (r s : Rate) (e f : Nat) :
    takt r e false true = (e, Q) ∧ takt s f false true = (f, Q) := ⟨rfl,rfl⟩

def rate (vorlage frei : Rate) (t : Nat) : Rate :=
  if t < 32 then vorlage else frei

/-- Keine Rückmeldung und nur ein einziger Impuls beim Vorlagenbeginn. -/
def ladung (vorlage frei : Rate) (alt : Nat) : Nat → Nat
  | 0 => alt
  | t+1 => (takt (rate vorlage frei t) (ladung vorlage frei alt t) false (decide (t = 0))).2

def rest (r : Rate) : Nat → Nat
  | 0 => Q
  | n+1 => k r * rest r n / 64

/-- Nach dem Startimpuls in Takt 0 sind am Eingang von Takt n+1
genau n Abrundungen mit der Rate des Vorlagenfensters erfolgt. -/
theorem nach_impuls (r s : Rate) (alt n : Nat) (h : n < 32) :
    ladung r s alt (n+1) = rest r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ladung, ih (by omega), rest]
    simp [rate, h, takt]

def ankunft (r s : Rate) (alt t : Nat) :=
  (takt (rate r s t) (ladung r s alt t) false (decide (t = 0))).1

/-- Die alte Ladung kann aus beliebig verschiedenen früheren Raten
stammen. Auch die neue Rate des freien Fensters darf verschieden sein. -/
theorem erste_wahl (r s s' : Rate) (alt alt' : Nat) :
    ankunft r s alt 32 = rest r 31 ∧
    ankunft r s alt 32 = ankunft r s' alt' 32 := by
  have a : ankunft r s alt 32 = rest r 31 := nach_impuls r s alt 31 (by decide)
  have b : ankunft r s' alt' 32 = rest r 31 := nach_impuls r s' alt' 31 (by decide)
  exact ⟨a, a.trans b.symm⟩

theorem werte (s : Rate) (alt : Nat) :
    ankunft schnell s alt 32 = 1041 ∧ ankunft langsam s alt 32 = 40209 := by
  rw [(erste_wahl schnell s s alt alt).1, (erste_wahl langsam s s alt alt).1]
  decide +kernel

/-- Bereits im zweiten freien Takt kann sich der Tausch auswirken,
sofern weder eine Kopie noch ein neuer Impuls eingreift. -/
theorem danach (alt : Nat) :
    ankunft schnell schnell alt 33 = 910 ∧ ankunft schnell langsam alt 33 = 1024 ∧
    ankunft langsam schnell alt 33 = 35182 ∧ ankunft langsam langsam alt 33 = 39580 := by
  have schritt (r s : Rate) : ankunft r s alt 33 = k s * ankunft r s alt 32 / 64 := rfl
  rw [schritt, schritt, schritt, schritt, (werte schnell alt).1, (werte langsam alt).1,
      (werte schnell alt).2, (werte langsam alt).2]
  decide +kernel

end Research.CueTiming
