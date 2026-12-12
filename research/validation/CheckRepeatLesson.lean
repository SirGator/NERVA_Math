import Mathlib

/-!
H169. Wiederholungen einer fest vorgegebenen Folge lokaler Beobachtungen.
x ist der zum Lernen verwendete Bildeingang, z die örtliche Erregung.
Bei verzögertem Eingang kann der Beginn der nächsten Folge von der ersten
Beobachtung der ursprünglichen Folge abweichen. Die Rechnungen gelten für
exakte ganze Zahlen und dasselbe Ablesebild q. Sie betreffen die Rate beim
Ablesen, nicht den fortgeschriebenen Motorzustand während des Unterrichts.
-/
namespace Research.RepeatLesson
open Finset

abbrev Bild (J : Type) := J → ℤ
abbrev Beobachtung (J : Type) := Bild J × ℤ

structure Summen (J : Type) where
  n : ℤ
  sx : Bild J
  sz : ℤ
  sxz : Bild J

variable {J : Type}

def zaehle : List (Beobachtung J) → Summen J
  | [] => ⟨0, fun _ => 0, 0, fun _ => 0⟩
  | (x,z) :: rest =>
    let s := zaehle rest
    ⟨s.n + 1, fun j => s.sx j + x j, s.sz + z, fun j => s.sxz j + x j * z⟩

def kopien (xs : List (Beobachtung J)) : ℕ → List (Beobachtung J)
  | 0 => []
  | k+1 => xs ++ kopien xs k

def vielfach (s : Summen J) (k : ℕ) : Summen J :=
  ⟨k * s.n, fun j => k * s.sx j, k * s.sz, fun j => k * s.sxz j⟩

def C (s : Summen J) (j : J) : ℤ := s.n * s.sxz j - s.sx j * s.sz

def D [Fintype J] (s : Summen J) (q : Bild J) : ℤ :=
  ∑ j, C s j * (s.n * q j - s.sx j)

def rate (d : ℤ) : ℕ := if d < 0 then 56 else 63

theorem anhaengen (xs ys : List (Beobachtung J)) :
    zaehle (xs ++ ys) =
      let s := zaehle xs
      let t := zaehle ys
      ⟨s.n + t.n, fun j => s.sx j + t.sx j, s.sz + t.sz, fun j => s.sxz j + t.sxz j⟩ := by
  induction xs with
  | nil => simp [zaehle]
  | cons a xs ih =>
    rcases a with ⟨x,z⟩
    simp only [List.cons_append, zaehle, ih]
    congr 1 <;> first | ring1 | (funext j; ring)

/-- Mit jeder exakten Kopie werden alle vier Summen linear skaliert. -/
theorem summen (xs : List (Beobachtung J)) (k : ℕ) :
    zaehle (kopien xs k) = vielfach (zaehle xs) k := by
  induction k with
  | zero => simp [zaehle, kopien, vielfach]
  | succ k ih =>
    simp only [kopien, anhaengen, ih, vielfach, Nat.cast_succ]
    congr 1 <;> first | ring1 | (funext j; ring)

theorem quadratisch (s : Summen J) (k : ℕ) (j : J) :
    C (vielfach s k) j = (k : ℤ)^2 * C s j := by
  simp only [C, vielfach]
  ring

theorem kubisch [Fintype J] (s : Summen J) (k : ℕ) (q : Bild J) :
    D (vielfach s k) q = (k : ℤ)^3 * D s q := by
  rw [D, D, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [quadratisch]
  simp only [vielfach]
  ring

theorem vorzeichen [Fintype J] (xs : List (Beobachtung J)) (k : ℕ) (hk : 0 < k)
    (q : Bild J) :
    let a := D (zaehle (kopien xs k)) q
    let b := D (zaehle xs) q
    (a < 0 ↔ b < 0) ∧ (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b) ∧ rate a = rate b := by
  have pos : 0 < (k : ℤ)^3 := by positivity
  have neg (z : ℤ) : (k : ℤ)^3 * z < 0 ↔ z < 0 := by
    simpa using (mul_lt_mul_iff_right₀ pos : (k : ℤ)^3 * z < (k : ℤ)^3 * 0 ↔ z < 0)
  simp only [summen, kubisch, rate, neg, mul_pos_iff_of_pos_left pos,
    mul_eq_zero, pos.ne', false_or, true_and]

/-- u, v, w sind die Abweichungen der drei Merkmalsummen von der
exakten Verdopplung. Die Anzahl der Beobachtungen bleibt 2n. -/
def veraendert (s : Summen J) (u : Bild J) (v : ℤ) (w : Bild J) : Summen J :=
  ⟨2 * s.n, fun j => 2 * s.sx j + u j, 2 * s.sz + v, fun j => 2 * s.sxz j + w j⟩

theorem erster (x y : Bild J) (z t : ℤ) (rest : List (Beobachtung J)) :
    zaehle (((x,z) :: rest) ++ ((y,t) :: rest)) =
      veraendert (zaehle ((x,z) :: rest)) (fun j => y j - x j) (t - z)
        (fun j => y j * t - x j * z) := by
  rw [anhaengen]
  simp only [zaehle, veraendert]
  congr 1 <;> first | ring1 | (funext j; ring)

theorem koeffizient (s : Summen J) (u : Bild J) (v : ℤ) (w : Bild J) (j : J) :
    C (veraendert s u v w) j =
      4 * C s j + 2 * s.n * w j - 2 * s.sx j * v - 2 * s.sz * u j - u j * v := by
  simp only [C, veraendert]
  ring

theorem strom [Fintype J] (s : Summen J) (u : Bild J) (v : ℤ) (w q : Bild J) :
    let t := veraendert s u v w
    D t q - 8 * D s q =
      (∑ j, (C t j - 4 * C s j) * (2 * (s.n * q j - s.sx j))) - ∑ j, C t j * u j := by
  dsimp only
  simp only [D, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [veraendert]
  ring

/-- Ein Kontakt. In der zweiten Kopie ändert sich nur das erste
Paar aus Bildwert und Erregung von (0,0) auf (3,3). -/
theorem wechsel :
    let e := fun x z : ℤ => ((fun _ : Unit => x), z)
    let xs := [e 0 0, e 1 1]
    let ys := [e 3 3, e 1 1]
    let q := fun _ : Unit => (1 : ℤ)
    D (zaehle xs) q = 1 ∧ D (zaehle (xs ++ xs)) q = 8 ∧
    D (zaehle (xs ++ ys)) q = -19 ∧
    rate (D (zaehle (xs ++ xs)) q) = 63 ∧ rate (D (zaehle (xs ++ ys)) q) = 56 := by
  norm_num [D, C, zaehle, rate]

end Research.RepeatLesson
