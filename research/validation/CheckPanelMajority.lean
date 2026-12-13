import Mathlib

/-!
H183. Lokale Erregung durch eine strikte Mehrheit unter den aktiven
3×3-Änderungsmustern. a zählt die verschiedenen aktiven Muster. z zählt
diejenigen davon, für die diese Zelle einen leitenden Kontakt besitzt.
Die Herkunft der eingesetzten Zahlen aus Bildern ist gesondert zu prüfen.
Die Regel entscheidet über eine Beobachtung für den Lernspeicher.
Aus ihr allein folgt keine Taste und keine Antwort auf einen Auftrag.
-/
namespace Research.PanelMajority
open Finset

def erregung (a z : ℕ) : ℤ := if 2*z > a then 1 else 0

theorem mehrheit (a z : ℕ) : erregung a z = 1 ↔ a - z < z := by
  unfold erregung
  split <;> omega

/-- Gezählt werden nur aktive Muster ohne leitenden Kontakt. Ein
vorhandener Kontakt zu einem inaktiven Muster zählt auf keiner Seite. -/
theorem aktive_muster {M : Type} [DecidableEq M] (aktiv leitend : Finset M) :
    erregung aktiv.card (aktiv ∩ leitend).card = 1 ↔
      (aktiv \ leitend).card < (aktiv ∩ leitend).card := by
  have h := card_sdiff_add_card_inter aktiv leitend
  rw [mehrheit]
  omega

/-- Selbst wenn alle leitenden Kontakte getroffen werden, genügt
genau die Hälfte nicht. Auch ein leeres Änderungsbild ergibt null. -/
theorem hemmung (a z gesamt : ℕ) (hz : z ≤ gesamt) (ha : 2*gesamt ≤ a) :
    erregung a z = 0 := by
  simp [erregung, show 2*z ≤ a by omega]

theorem kontaktgrenze {M : Type} [DecidableEq M] (aktiv leitend : Finset M)
    (h : 2 * leitend.card ≤ aktiv.card) :
    erregung aktiv.card (aktiv ∩ leitend).card = 0 :=
  hemmung _ _ _ (card_le_card inter_subset_right) h

theorem breite (a z : ℕ) (ha : 216 ≤ a) (hz : z ≤ 86) : erregung a z = 0 :=
  hemmung a z 86 hz (by omega)

theorem stille (a : ℕ) : erregung a 0 = 0 :=
  hemmung a 0 0 le_rfl (Nat.zero_le a)

/- Die vier Positionen stehen in dieser Reihenfolge für b, n, k, q. -/
def muster : Fin 4 → ℕ := ![107, 81, 93, 104]
def trefferP : Fin 4 → ℕ := ![94, 80, 75, 74]
def trefferZ : Fin 4 → ℕ := ![70, 62, 62, 70]

/-- Beim Erscheinen liegen beide Zellen über der Hälfte. -/
theorem erscheinen (i : Fin 4) :
    erregung (muster i) (trefferP i) = 1 ∧ erregung (muster i) (trefferZ i) = 1 := by
  fin_cases i <;> decide

/-- Bei denselben 50 Treffern liegt die Grenze bei 100 aktiven Mustern.
Das Löschen von n und k ergibt daher dieselbe Erregung wie ihr Erscheinen. -/
theorem loeschen (i : Fin 4) :
    erregung (muster i) 50 = (![0, 1, 1, 0] : Fin 4 → ℤ) i := by
  fin_cases i <;> decide

theorem grenze (a : ℕ) : erregung a 50 = 1 ↔ a < 100 := by
  rw [mehrheit]
  omega

section Wiederholung

/- Jede Beobachtung behält ihr Bild und ihre Musterzahlen. Der Index
T × Fin u enthält jedes ursprüngliche Fenster genau u-mal. Bei einem
erneuten Durchlauf mit anderen Übergangsbildern wäre dies neu zu prüfen. -/
variable {T J : Type} [Fintype T] [Fintype J]

def strom (x : T → J → ℤ) (a z : T → ℕ) (q : J → ℤ) : ℤ :=
  let n : ℤ := Fintype.card T
  ∑ j, (n * (∑ t, x t j * erregung (a t) (z t)) -
      (∑ t, x t j) * (∑ t, erregung (a t) (z t))) *
      Int.sign (n * q j - ∑ t, x t j)

def kopiert {V : Type} (u : ℕ) (f : T → V) : T × Fin u → V := fun t => f t.1

variable (x : T → J → ℤ) (a z : T → ℕ) (q : J → ℤ) (u : ℕ) (hu : 0 < u)
include hu

/-- Bei der signierten Auslesung skaliert der Strom quadratisch mit
der Zahl vollständiger Kopien, auch für Kontakte mit Y = 0. -/
theorem quadratisch :
    strom (kopiert u x) (kopiert u a) (kopiert u z) q = (u : ℤ)^2 * strom x a z q := by
  have pos : (0 : ℤ) < u := by exact_mod_cast hu
  simp only [strom, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [kopiert, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have hy : (Fintype.card T : ℤ)*u*q j - (u : ℤ)*(∑ t, x t j) =
      (u : ℤ)*((Fintype.card T : ℤ)*q j - ∑ t, x t j) := by ring
  rw [hy, Int.sign_mul, Int.sign_eq_one_of_pos pos]
  ring

theorem vorzeichen :
    Int.sign (strom (kopiert u x) (kopiert u a) (kopiert u z) q) =
      Int.sign (strom x a z q) := by
  rw [quadratisch x a z q u hu, Int.sign_mul, Int.sign_eq_one_of_pos (by positivity), one_mul]

end Wiederholung
end Research.PanelMajority
