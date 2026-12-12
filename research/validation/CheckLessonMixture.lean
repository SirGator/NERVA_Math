import Mathlib

/-!
H172. Zwei gleich lange Abschnitte einer aufgezeichneten Beobachtungsfolge.
x bezeichnet den lokalen Bildeingang an Kontakt j und z die Erregung der
Zelle. Jede virtuelle Kopie behält alle aufgezeichneten Paare (x,z) bei.
Das ist eine Auswertung exakter ganzer Zahlen. Ein erneuter Netzlauf
könnte am Übergang andere Beobachtungen liefern.
-/
namespace Research.LessonMixture
open Finset

abbrev Bild (J : Type) := J → ℤ

structure Summen (J : Type) where
  n : ℕ
  sx : Bild J
  sz : ℤ
  sxz : Bild J

variable {J : Type} (a b : Summen J)

def C (a : Summen J) (j : J) : ℤ := a.n * a.sxz j - a.sx j * a.sz

def D [Fintype J] (a : Summen J) (q : Bild J) : ℤ :=
  ∑ j, C a j * (a.n * q j - a.sx j)

/-- k vollständige Kopien von a und l vollständige Kopien von b. -/
def mischung (k l : ℕ) : Summen J :=
  ⟨k * a.n + l * b.n, fun j => k * a.sx j + l * b.sx j,
   k * a.sz + l * b.sz, fun j => k * a.sxz j + l * b.sxz j⟩

/-- Bei gleicher Länge kann bereits die gemeinsame Verschiebung von
Bildwert und Erregung zwischen den Abschnitten den Koeffizienten ändern. -/
def zwischen (j : J) : ℤ := (a.sx j - b.sx j) * (a.sz - b.sz)

theorem koeffizient_k_l (gleich : a.n = b.n) (k l : ℕ) (j : J) :
    C (mischung a b k l) j =
      ((k : ℤ) + l) * (k * C a j + l * C b j) + (k : ℤ) * l * zwischen a b j := by
  simp only [C, mischung, zwischen, gleich, Nat.cast_add, Nat.cast_mul]
  ring

theorem koeffizient (gleich : a.n = b.n) (j : J) :
    C (mischung a b 1 1) j = 2 * C a j + 2 * C b j + zwischen a b j := by
  rw [koeffizient_k_l a b gleich]
  simp only [Nat.cast_one]
  ring

variable [Fintype J]

/-- Derselbe Zentrierungsterm fällt beim Abziehen zweier Ablesungen weg. -/
theorem differenz (q r : Bild J) :
    D a q - D a r = ∑ j, (a.n : ℤ) * C a j * (q j - r j) := by
  rw [D, D, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem kontrast_k_l (gleich : a.n = b.n) (k l : ℕ) (q r : Bild J) :
    D (mischung a b k l) q - D (mischung a b k l) r =
      ((k : ℤ) + l)^2 * (k * (D a q - D a r) + l * (D b q - D b r)) +
      ((k : ℤ) + l) * k * l * a.n * ∑ j, zwischen a b j * (q j - r j) := by
  rw [differenz, differenz, differenz]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [koeffizient_k_l a b gleich]
  simp only [mischung, gleich, Nat.cast_add, Nat.cast_mul]
  ring

/-- Der Kontrast der Gesamtfolge setzt sich aus beiden lokalen
Kontrasten und dem Beitrag der verschiedenen Randsummen zusammen. -/
theorem kontrast (gleich : a.n = b.n) (q r : Bild J) :
    D (mischung a b 1 1) q - D (mischung a b 1 1) r =
      4 * (D a q - D a r) + 4 * (D b q - D b r) +
      2 * (a.n : ℤ) * ∑ j, zwischen a b j * (q j - r j) := by
  rw [kontrast_k_l a b gleich]
  simp only [Nat.cast_one]
  ring

/-- Gegenbeispiel für einen Kontakt mit den Paaren (0,4), (1,5)
und (4,0), (5,1). Beide Abschnitte haben positiven Kontrast.
Die Differenz der Randsummen kehrt ihn in der Mischung um. -/
theorem umkehr :
    let a : Summen Unit := ⟨2, fun _ => 1, 9, fun _ => 5⟩
    let b : Summen Unit := ⟨2, fun _ => 9, 1, fun _ => 5⟩
    let q : Bild Unit := fun _ => 1
    let r : Bild Unit := fun _ => 0
    D a q - D a r = 2 ∧ D b q - D b r = 2 ∧
    D (mischung a b 1 1) q - D (mischung a b 1 1) r = -240 := by
  norm_num [D, C, mischung]

/-- Die vier Koeffizienten eines Stroms in der Reihenfolge k³, k²l, kl², l³. -/
structure Zeile where
  c30 : ℤ
  c21 : ℤ
  c12 : ℤ
  c03 : ℤ

def wert (u : Zeile) (k l : ℕ) : ℤ :=
  (k : ℤ)^3 * u.c30 + (k : ℤ)^2 * l * u.c21 +
    (k : ℤ) * (l : ℤ)^2 * u.c12 + (l : ℤ)^3 * u.c03

def M (j : J) := C a j + C b j + zwischen a b j
def Y (a : Summen J) (q : Bild J) (j : J) : ℤ := a.n * q j - a.sx j

def zeile (q : Bild J) : Zeile :=
  ⟨D a q,
   ∑ j, (M a b j * Y a q j + C a j * Y b q j),
   ∑ j, (M a b j * Y b q j + C b j * Y a q j),
   D b q⟩

theorem kubisch (gleich : a.n = b.n) (k l : ℕ) (q : Bild J) :
    D (mischung a b k l) q = wert (zeile a b q) k l := by
  simp only [wert, zeile, D, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [koeffizient_k_l a b gleich]
  simp only [mischung, M, Y, gleich, Nat.cast_add, Nat.cast_mul]
  ring

/- Die Herkunft der folgenden vier Zeilen aus dem Archiv ist eine
gesonderte Messfrage. Jede Zeile ist direkt mit den vier gespeicherten
Koeffizienten vergleichbar. -/
def w40 : Zeile := ⟨-2418246976, 13280146648, -3762564286, -375456480⟩
def w41 : Zeile := ⟨-53149888, 17860632568, -1840061470, -668342496⟩
def x40 : Zeile := ⟨-2502679968, 11124451212, -3889841778, -423002112⟩
def x41 : Zeile := ⟨-238984416, 15483163308, -2091741714, -719918592⟩

/-- Bis einschließlich l = 3k kann der Strom von 40 den von 41
nicht übersteigen. Das schließt auch k = l = 0 ein. -/
theorem bis_dreifach (k l : ℕ) (h : l ≤ 3 * k) :
    wert w40 k l ≤ wert w41 k l ∧ wert x40 k l ≤ wert x41 k l := by
  have grenze : (l : ℤ) ≤ 3 * (k : ℤ) := by exact_mod_cast h
  have hl := mul_le_mul_of_nonneg_right grenze (sq_nonneg (l : ℤ))
  have a : 0 ≤ (k : ℤ)^3 := by positivity
  have b : 0 ≤ (k : ℤ)^2 * l := by positivity
  have c : 0 ≤ (k : ℤ) * (l : ℤ)^2 := by positivity
  simp only [wert, w40, w41, x40, x41]
  constructor <;> linarith only [hl, a, b, c]

/-- Oberhalb der Grenze ergibt das Einsetzen von l = 3k + t mit
positivem t in beiden Zellen einen strikt negativen Strom für 40. -/
theorem ueber_dreifach (k l : ℕ) (h : 3 * k < l) :
    wert w40 k l < 0 ∧ wert x40 k l < 0 := by
  obtain ⟨t, ht, rfl⟩ := exists_pos_add_of_lt h
  have a : 0 ≤ (k : ℤ)^3 := by positivity
  have b : 0 ≤ (k : ℤ)^2 * t := by positivity
  have c : 0 ≤ (k : ℤ) * (t : ℤ)^2 := by positivity
  have d : 0 < (t : ℤ)^3 := by positivity
  simp only [wert, w40, x40, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> linarith only [a, b, c, d]

/-- Die Kombination „langsame Abnahme bei 40, schnelle bei 41“
ist für diese Zeilen unmöglich. Die Aussage betrifft allein den
lokalen Ratenvergleich und entscheidet keine spätere Tastenwahl. -/
theorem untrennbar (k l : ℕ) :
    ¬ (0 ≤ wert w40 k l ∧ wert w41 k l < 0) ∧
    ¬ (0 ≤ wert x40 k l ∧ wert x41 k l < 0) := by
  rcases le_or_gt l (3 * k) with h | h
  · obtain ⟨hw,hx⟩ := bis_dreifach k l h
    exact ⟨fun ⟨a,b⟩ => b.not_ge (a.trans hw), fun ⟨a,b⟩ => b.not_ge (a.trans hx)⟩
  · obtain ⟨hw,hx⟩ := ueber_dreifach k l h
    exact ⟨fun ⟨a,_⟩ => hw.not_ge a, fun ⟨a,_⟩ => hx.not_ge a⟩

end Research.LessonMixture
