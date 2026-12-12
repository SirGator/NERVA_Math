import Mathlib

/-!
H162. In der Summe über t = 0,…,n−1 gehört die lokale Erregung
z(t+1) entweder zum vorigen Bild x(t) oder zum aktuellen x(t+1).
x(0) ist das letzte Bild des Vorgängers. Alle Erregungen und das
Ablesebild q bleiben beim Vergleich gleich. Die ganzzahlige Rechnung
betrifft eine lokale Zelle und setzt keine Motorentscheidung voraus.
-/
namespace Research.LearningLag
open Finset

abbrev Bild (J : Type) := J → ℤ
variable {J : Type}

def aktuell (x : ℕ → Bild J) (t : ℕ) := x (t+1)
def sx (n : ℕ) (x : ℕ → Bild J) (j : J) := ∑ t ∈ range n, x t j
def sz (n : ℕ) (z : ℕ → ℤ) := ∑ t ∈ range n, z (t+1)
def sxz (n : ℕ) (x : ℕ → Bild J) (z : ℕ → ℤ) (j : J) :=
  ∑ t ∈ range n, x t j * z (t+1)
def C (n : ℕ) (x : ℕ → Bild J) (z : ℕ → ℤ) (j : J) :=
  (n : ℤ) * sxz n x z j - sx n x j * sz n z

theorem rand (n : ℕ) (x : ℕ → Bild J) (j : J) :
    sx n x j - sx n (aktuell x) j = x 0 j - x n j := by
  induction n with
  | zero => simp [sx]
  | succ n ih =>
    simp only [sx, sum_range_succ, aktuell] at *
    omega

theorem koeffizient (n : ℕ) (x : ℕ → Bild J) (z : ℕ → ℤ) (j : J) :
    C n x z j - C n (aktuell x) z j =
      (n : ℤ) * (∑ t ∈ range n, (x t j - x (t+1) j) * z (t+1)) -
        (x 0 j - x n j) * sz n z := by
  rw [← rand n x j]
  simp only [C, sxz, sub_mul, sum_sub_distrib, aktuell]
  ring

/-- Nur der erste Eingang zur verzögerten Lernregel ändert sich.
Bei z(1) gleich dem Mittel aller z verschwindet sein Beitrag zu C.
Die Zentrierung kann sich dabei weiterhin ändern. -/
theorem erster (m : ℕ) (x y : ℕ → Bild J) (z : ℕ → ℤ) (j : J)
    (gleich : aktuell x = aktuell y) :
    sx (m+1) x j - sx (m+1) y j = x 0 j - y 0 j ∧
    C (m+1) x z j - C (m+1) y z j =
      (x 0 j - y 0 j) * (((m+1 : ℕ) : ℤ) * z 1 - sz (m+1) z) := by
  have h (t : ℕ) : x (t+1) j = y (t+1) j := congrFun (congrFun gleich t) j
  simp only [C, sxz, sx, sum_range_succ', h]
  constructor <;> ring

def D [Fintype J] (n : ℕ) (x : ℕ → Bild J) (z : ℕ → ℤ) (q : Bild J) :=
  ∑ j, C n x z j * ((n : ℤ) * q j - sx n x j)

/-- Zuerst werden die Koeffizienten bei alter Zentrierung gewechselt,
dann die Zentrierung mit den bereits gewechselten Koeffizienten.
Der zweite Term ist unabhängig vom gemeinsamen Ablesebild. -/
theorem ablesung [Fintype J] (n : ℕ) (x : ℕ → Bild J) (z : ℕ → ℤ) (q : Bild J) :
    D n x z q - D n (aktuell x) z q =
      (∑ j, (C n x z j - C n (aktuell x) z j) * ((n : ℤ) * q j - sx n (aktuell x) j)) -
      ∑ j, C n x z j * (x 0 j - x n j) := by
  simp only [D, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← rand n x j]
  ring

/-- Zwei Schritte mit Bildern 0,1,0 und Erregungen 1,0. Trotz
identischer Zentrierung wechseln die Ströme bei q = 1 das Vorzeichen. -/
theorem gleicher_rand :
    let x := fun (t : ℕ) (_ : Unit) => if t = 1 then (1 : ℤ) else 0
    let z := fun t : ℕ => if t = 1 then (1 : ℤ) else 0
    x 0 = x 2 ∧ sx 2 x () = sx 2 (aktuell x) () ∧
    D 2 x z (fun _ => 1) = -1 ∧ D 2 (aktuell x) z (fun _ => 1) = 1 := by
  simp [D, C, sxz, sx, sz, aktuell]

end Research.LearningLag
