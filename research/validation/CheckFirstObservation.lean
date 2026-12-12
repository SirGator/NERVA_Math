import Mathlib

/-!
H150. J bezeichnet die Helligkeitskanäle einer einzelnen Zelle.
Jede Messung enthält ein beliebiges Bild und die zugehörige lokale
Erregung. Beim Eingriff bleibt das erste Bild in der Messreihe.
Die Rechnung betrifft die Zähler und die Wahl der Abklingzeit.
-/
namespace Research.FirstObservation
variable {J : Type} [Fintype J]

abbrev Bild (J : Type) := J → ℤ
abbrev Reihe (J : Type) := List (Bild J × ℤ)

def sx (r : Reihe J) (j : J) := (r.map fun p => p.1 j).sum
def sz (r : Reihe J) := (r.map Prod.snd).sum
def sxz (r : Reihe J) (j : J) := (r.map fun p => p.1 j * p.2).sum

def strom (r : Reihe J) (x : Bild J) :=
  ∑ j, ((r.length : ℤ) * sxz r j - sx r j * sz r) * (r.length * x j - sx r j)

/-- Der abzuziehende Anteil verwendet n und Σx der vollständigen Folge. -/
def anteil (r : Reihe J) (x₀ x : Bild J) (z₀ : ℤ) :=
  let n : ℤ := r.length + 1
  let s := sx ((x₀,z₀) :: r)
  z₀ * ∑ j, (n * x₀ j - s j) * (n * x j - s j)

/-- Direkte Neuberechnung mit z₀ = 0 stimmt mit einmaligem Abzug überein. -/
theorem abzug (r : Reihe J) (x₀ x : Bild J) (z₀ : ℤ) :
    strom ((x₀,z₀) :: r) x - anteil r x₀ x z₀ = strom ((x₀,0) :: r) x := by
  simp only [strom, anteil, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [sx, sz, sxz]
  ring

/-- Auch bei verschiedenen ersten Bildern genügt Gleichheit der Zahl
der Messungen, der gesamten Helligkeitssummen und der beiden übrigen
Erregungsstatistiken nach dem ersten Schritt. Beide Ablesungen sehen x. -/
theorem gleiche_korrektur (r s : Reihe J) (a b x : Bild J) (u v : ℤ)
    (laenge : r.length = s.length)
    (hell : sx ((a,u) :: r) = sx ((b,v) :: s))
    (erregung : sz r = sz s) (produkte : sxz r = sxz s) :
    strom ((a,u) :: r) x - anteil r a x u =
    strom ((b,v) :: s) x - anteil s b x v := by
  rw [abzug, abzug]
  have h : sx ((a,0) :: r) = sx ((b,0) :: s) := by
    funext j
    simpa [sx] using congrFun hell j
  have z : sz ((a,0) :: r) = sz ((b,0) :: s) := by
    simpa [sz] using erregung
  have p : sxz ((a,0) :: r) = sxz ((b,0) :: s) := by
    funext j
    simpa [sxz] using congrFun produkte j
  simp only [strom, List.length_cons, laenge, h, z, p]

/-- Grenzfall Null zählt zur langsamen Variante. -/
def faktor (i : ℤ) : ℕ := if i < 0 then 56 else 63

theorem wechsel (r : Reihe J) (x₀ x : Bild J) (z₀ : ℤ) :
    let i := strom ((x₀,z₀) :: r) x
    let d := anteil r x₀ x z₀
    faktor i ≠ faktor (strom ((x₀,0) :: r) x) ↔
      (i < 0 ∧ d ≤ i) ∨ (0 ≤ i ∧ i < d) := by
  rw [← abzug r x₀ x z₀]
  dsimp only [faktor]
  split_ifs <;> omega

end Research.FirstObservation
