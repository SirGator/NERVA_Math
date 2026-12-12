import Mathlib

/-!
H173. Ein einzelner Kontakt mit aufgezeichneten Beobachtungen x, z und
Testwert q. Die Umkodierungen wirken auf alle Beobachtungen. Für q
gilt dieselbe Kodierung wie für x. Wir rechnen exakt ganzzahlig ohne
Rundung oder Abschneiden. Einflüsse auf andere Kontakte und die
Leistung in der VM sind gesonderte empirische Fragen.
-/
namespace Research.ContactResponse
open Finset

variable {I : Type} [Fintype I] (x z : I → ℤ)

def X := ∑ i, x i
def Z := ∑ i, z i
def P := ∑ i, x i * z i
def Q := ∑ i, (x i)^2

def V := (Fintype.card I : ℤ) * Q x - (X x)^2
def C := (Fintype.card I : ℤ) * P x z - X x * Z z
def Y (q : ℤ) := (Fintype.card I : ℤ) * q - X x

/-- Paardifferenzen eliminieren konstante Verschiebungen beider Eingänge. -/
theorem paare :
    2 * C x z = ∑ i, ∑ j, (x i - x j) * (z i - z j) := by
  simp only [C, X, Z, P, sub_mul, mul_sub, sum_sub_distrib, sum_const,
    nsmul_eq_mul, card_univ, ← mul_sum, ← sum_mul]
  ring

theorem quadrate :
    2 * V x = ∑ i, ∑ j, (x i - x j)^2 := by
  simpa only [C, P, X, Z, V, Q, pow_two] using paare x x

theorem nichtnegativ : 0 ≤ V x := by
  have h : 0 ≤ 2 * V x := by
    rw [quadrate]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  omega

theorem konstant (h : V x = 0) : ∀ i j, x i = x j := by
  have null := (quadrate x).symm.trans (by rw [h, mul_zero] : 2 * V x = 0)
  intro i j
  have zeile := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp null i (mem_univ i)
  have wert := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp zeile j (mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp wert)

theorem ohne_streuung (h : V x = 0) : C x z = 0 := by
  have null : 2 * C x z = 0 := by
    rw [paare]
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [konstant x h i j, sub_self, zero_mul]
  omega

def affin {I : Type} (x : I → ℤ) (a b : ℤ) (i : I) := a * x i + b

theorem kovarianz (a b c d : ℤ) :
    C (affin x a b) (affin z c d) = a * c * C x z := by
  have h : 2 * C (affin x a b) (affin z c d) = (a * c) * (2 * C x z) := by
    rw [paare, paare]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold affin
    ring
  linarith

theorem streuung (a b : ℤ) : V (affin x a b) = a^2 * V x := by
  simpa only [C, X, Z, V, P, Q, pow_two] using kovarianz x x a b a b

theorem zentriert (a b q : ℤ) :
    Y (affin x a b) (a * q + b) = a * Y x q := by
  simp only [Y, X, affin, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum]
  ring

/-- Die Stärke des ursprünglichen Beitrags skaliert quadratisch
mit der Bildskala und linear mit der Skala der lokalen Erregung. -/
theorem roh (a b c d q : ℤ) :
    C (affin x a b) (affin z c d) * Y (affin x a b) (a * q + b) =
      a^2 * c * (C x z * Y x q) := by
  rw [kovarianz, zentriert]
  ring

/-- Bei positiven Skalen bleibt das Produkt der Vorzeichen exakt
gleich, auch wenn einer der beiden Faktoren null ist. -/
theorem vorzeichen (a b c d q : ℤ) (ha : 0 < a) (hc : 0 < c) :
    Int.sign (C (affin x a b) (affin z c d)) *
      Int.sign (Y (affin x a b) (a * q + b)) =
    Int.sign (C x z) * Int.sign (Y x q) := by
  rw [kovarianz, zentriert]
  simp only [Int.sign_mul, Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos hc, one_mul]

/-- Der zusätzliche quadratische Vorzeichenfaktor ändert auch bei null
den Beitrag nicht. -/
theorem faktor (y : ℤ) : y * Int.sign y ^ 2 = y := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    ring
  · rw [h, zero_mul]
  · rw [Int.sign_eq_one_of_pos h]
    ring

/-- Wird nur die Kovarianz auf das Vorzeichen begrenzt, verschwinden
beide Verschiebungen. Der Faktor a bleibt erhalten. Dies gilt auch
ohne die Voraussetzung V > 0. -/
theorem teilweise (a b c d q : ℤ) (ha : 0 < a) (hc : 0 < c) :
    Int.sign (C (affin x a b) (affin z c d)) * Y (affin x a b) (a * q + b) *
      Int.sign (Y (affin x a b) (a * q + b)) ^ 2 =
    a * (Int.sign (C x z) * Y x q * Int.sign (Y x q) ^ 2) := by
  rw [kovarianz, zentriert]
  simp only [Int.sign_mul, Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos hc, one_mul]
  ring

/-- H174. Wird nur die Abweichung vom Bildmittel auf ihr Vorzeichen begrenzt,
bleibt bei positiver Bildskala genau der Faktor a * c erhalten. -/
theorem bildbegrenzt (a b c d q : ℤ) (ha : 0 < a) :
    C (affin x a b) (affin z c d) * Int.sign (Y (affin x a b) (a * q + b)) =
      a * c * (C x z * Int.sign (Y x q)) := by
  rw [kovarianz, zentriert, Int.sign_mul, Int.sign_eq_one_of_pos ha, one_mul, mul_assoc]

theorem betrag_vorzeichen (y : ℤ) : |Int.sign y| ≤ |y| := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, abs_neg, abs_one, abs_of_neg h]
    omega
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h, abs_one, abs_of_pos h]
    omega

/-- Die Schranken gelten für die Beträge einzelner ganzzahliger Beiträge.
In einer Summe können sich positive und negative Beiträge aufheben. -/
theorem betrag (k y : ℤ) : |k * Int.sign y| ≤ |k * y| := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (betrag_vorzeichen y) (abs_nonneg k)

theorem doppelt_begrenzt (k y : ℤ) : |Int.sign k * Int.sign y| ≤ |k * Int.sign y| := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (betrag_vorzeichen k) (abs_nonneg _)

end Research.ContactResponse
