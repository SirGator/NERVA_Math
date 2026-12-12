import Mathlib

/-!
H171. Für eine lokale Zelle und ihre Kontakte j bezeichnet s den
gemeinsamen Anfang. a und b enthalten nur die zusätzlich beobachteten
Bilder und Erregungen. Die Differenzen laufen von b nach a, also
„varied“ minus „crossed“. Bei zweimal 96 Bildern ist die Gesamtzahl
N = 192. Ob die Randsummen übereinstimmen, muss am Archiv geprüft werden.
Alle Aussagen betreffen ganzzahlige Ströme vor der Wahl der Abklingrate.
-/
namespace Research.VariedLesson
open Finset

abbrev Bild (J : Type) := J → ℤ

structure Summen (J : Type) where
  n : ℕ
  sx : Bild J
  sz : ℤ
  sxz : Bild J

variable {J : Type} (s a b : Summen J)

def N (s a : Summen J) : ℤ := (s.n : ℤ) + (a.n : ℤ)
def X (s a : Summen J) (j : J) := s.sx j + a.sx j
def Z (s a : Summen J) := s.sz + a.sz

def C (s a : Summen J) (j : J) :=
  N s a * (s.sxz j + a.sxz j) - X s a j * Z s a

def D [Fintype J] (s a : Summen J) (q : Bild J) :=
  ∑ j, C s a j * (N s a * q j - X s a j)

/-- Beim Vergleich mit b enthält das Restglied auch das Produkt
beider Änderungen. Ein gemeinsamer Anfang kann die linearen Terme beeinflussen. -/
def rest (s a b : Summen J) (j : J) :=
  X s b j * (a.sz - b.sz) + Z s b * (a.sx j - b.sx j) +
    (a.sx j - b.sx j) * (a.sz - b.sz)

theorem koeffizient (gleich : a.n = b.n) (j : J) :
    C s a j - C s b j =
      N s a * (a.sxz j - b.sxz j) - rest s a b j := by
  simp only [C, rest, N, X, Z, gleich]
  ring

theorem gleiche_raender (gleich : a.n = b.n) (j : J)
    (hx : a.sx j = b.sx j) (hz : a.sz = b.sz) :
    C s a j - C s b j = N s a * (a.sxz j - b.sxz j) := by
  rw [koeffizient s a b gleich]
  simp [rest, hx, hz]

variable [Fintype J]

/-- Bei einer einzelnen Ansicht ändert sich außer C die Zentrierung
des Bildes. Sie lässt sich mit dem neuen Koeffizienten getrennt erfassen. -/
theorem strom (gleich : a.n = b.n) (q : Bild J) :
    D s a q - D s b q =
      (∑ j, (C s a j - C s b j) * (N s a * q j - X s b j)) -
      ∑ j, C s a j * (a.sx j - b.sx j) := by
  simp only [D, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [N, X, gleich]
  ring

/-- Der Zentrierungsterm ist unabhängig vom Testbild. Beim Vergleich
zweier Ansichten entfällt er, das Restglied in C kann bleiben. -/
theorem kontrast (gleich : a.n = b.n) (q r : Bild J) :
    (D s a q - D s a r) - (D s b q - D s b r) =
      N s a ^ 2 * (∑ j, (a.sxz j - b.sxz j) * (q j - r j)) -
      N s a * (∑ j, rest s a b j * (q j - r j)) := by
  have hn : N s b = N s a := by rw [N, N, gleich]
  simp only [D, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [hn, (sub_eq_iff_eq_add.mp (koeffizient s a b gleich j))]
  ring

/-- Bei gleichen Randsummen genügt die Differenz der Produktsummen.
Nur Kontakte mit verschiedenem Eingang bei q und r können beitragen. -/
theorem kontrast_gleiche_raender (gleich : a.n = b.n)
    (hx : ∀ j, a.sx j = b.sx j) (hz : a.sz = b.sz) (q r : Bild J) :
    (D s a q - D s a r) - (D s b q - D s b r) =
      N s a ^ 2 * (∑ j, (a.sxz j - b.sxz j) * (q j - r j)) := by
  rw [kontrast s a b gleich]
  simp [rest, hx, hz]

end Research.VariedLesson
