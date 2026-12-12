import Std

/-!
H161. Eine Verbindung ohne Kopie, ein einziger lokaler Impuls zu
Beginn der sichtbaren Vorlage. Ein Bild dauert 32 Takte. Das vorige
Bild bestimmt die Abklingrate im gesamten aktuellen Fenster. Die
Ladungen werden vor der Übertragung im jeweiligen Takt verglichen.
-/
namespace Research.CueDuration

inductive Rate where
  | schnell
  | langsam

open Rate

def k : Rate → Nat
  | schnell => 56
  | langsam => 63

def Q : Nat := 65536

def rest (r : Rate) (e : Nat) : Nat → Nat
  | 0 => e
  | t+1 => k r * rest r e t / 64

/-- Mit Impuls überschreibt der erste Takt die alte Ladung. Ohne
Impuls zerfällt diese auch im ersten Takt des ganzen Fensters. -/
def fenster (r : Rate) (e : Nat) (impuls : Bool) :=
  rest r (if impuls then Q else k r * e / 64) 31

theorem fortsetzen (r : Rate) (e t n : Nat) :
    rest r (rest r e t) n = rest r e (t+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rest, ih, Nat.add_succ, rest]

theorem ohne_impuls (r : Rate) (e : Nat) :
    fenster r e false = rest r e 32 := fortsetzen r e 1 31

structure Zustand where
  vorher : Rate
  ladung : Nat

def bild (s : Zustand) (neu : Rate) (impuls : Bool) : Zustand :=
  ⟨neu, fenster s.vorher s.ladung impuls⟩

/-- n weitere identische Vorschauen vor einer letzten Vorschau. -/
def vorher (s : Zustand) (p : Rate) : Nat → Zustand
  | 0 => s
  | n+1 => bild (vorher s p n) p false

def vorschau (s : Zustand) (p : Rate) (n : Nat) :=
  bild (vorher s p n) p false

def eins (p : Rate) := rest p Q 31
def zwei (p b : Rate) := rest b (eins p) 32

/-- Für jede positive Vorschauzeit in ganzen Bildern. Weder der alte
Ladungswert noch die Zahl der Zusatzbilder gehen in die beiden
Restladungen ein. Im zweiten Fenster wirkt die Rate des Buchstabens. -/
theorem dauer (s : Zustand) (n : Nat) (p b : Rate) :
    let a := bild (vorschau s p n) b true
    a.ladung = eins p ∧ (bild a b false).ladung = zwei p b :=
  ⟨rfl, ohne_impuls b (eins p)⟩

theorem werte :
    eins schnell = 1041 ∧ eins langsam = 40209 ∧
    zwei schnell schnell = 11 ∧ zwei schnell langsam = 618 ∧
    zwei langsam schnell = 557 ∧ zwei langsam langsam = 24279 := by
  decide +kernel

/-- Jeder Takt schwächt eine positive Ladung streng ab. -/
theorem schwaecher (r : Rate) (e t : Nat) :
    rest r e (t+1) ≤ rest r e t ∧
    (0 < rest r e t → rest r e (t+1) < rest r e t) := by
  rw [rest]
  cases r <;> simp only [k] <;> omega

theorem laenger (r : Rate) (e a b : Nat) (h : a ≤ b) :
    rest r e b ≤ rest r e a := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (schwaecher r e _).1 ih

theorem geordnet (r : Rate) (e f t : Nat) (h : e ≤ f) :
    rest r e t ≤ rest r f t := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [rest, rest]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ ih)

/-- Bei gleichem Vorlagenfaktor b sind die beiden Ladungen über
das ganze zweite Fenster bis zum ersten Takt danach verschieden.
Eine Kollision könnte sich bei gleicher Fortsetzung nicht auflösen. -/
theorem getrennt (b : Rate) (t : Nat) (ht : t ≤ 32) :
    rest b (eins schnell) t < rest b (eins langsam) t := by
  have ende : zwei schnell b < zwei langsam b := by cases b <;> decide +kernel
  apply Nat.lt_of_not_ge
  intro h
  have nach := geordnet b _ _ (32-t) h
  rw [fortsetzen, fortsetzen, Nat.add_sub_of_le ht] at nach
  exact Nat.not_le_of_lt ende nach

/-- Bei vertauschten Faktoren kann sich die Reihenfolge umkehren.
Kein einzelner monotoner Schwellenvergleich trennt beide Vorschauen
für alle möglichen Vorlagenfaktoren. -/
theorem umkehr :
    eins schnell < eins langsam ∧ zwei langsam schnell < zwei schnell langsam ∧
    ¬ ∃ schwelle : Nat, ∀ b : Rate, zwei schnell b < schwelle ∧ schwelle ≤ zwei langsam b := by
  have h : zwei langsam schnell < zwei schnell langsam := by decide +kernel
  refine ⟨by decide +kernel, h, ?_⟩
  rintro ⟨u, hu⟩
  exact Nat.not_le_of_lt h (Nat.le_trans (Nat.le_of_lt (hu langsam).1) (hu schnell).2)

/-- Beispiel eines nachgeschalteten Lesers. Verschiedene Ladungen
überschreiten hier beide dieselbe Schwelle. Aussagen über tatsächliche
LIF-Impulse benötigen außerdem Membranzustand und weitere Eingänge. -/
theorem gleiche_antwort :
    zwei schnell schnell ≠ zwei langsam schnell ∧
    10 ≤ zwei schnell schnell ∧ 10 ≤ zwei langsam schnell := by
  decide +kernel

end Research.CueDuration
