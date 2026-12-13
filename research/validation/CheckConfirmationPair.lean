import Mathlib

/-!
H189. Zwei vertauschte Aufträge A und B bei festem Lernstand.
q und B sind Stärke und gespeicherter Koeffizient je Kontakt. Die
Funktionen u und v liefern die Vorzeichen der zentrierten Bildeingänge
für die beiden Aufträge, einschließlich null. Die Identitäten gelten
sogar für beliebige ganzzahlige u und v. Alle Ströme sind in derselben
Einheit angegeben. Untersucht wird nur die lokale Nullschwelle.
-/
namespace Research.ConfirmationPair
open Finset

variable {J : Type} (q : J → ℕ) (B u v : J → ℤ)

def zusatz (s : J → ℤ) (T : Finset J) := ∑ j ∈ T, (q j : ℤ) * B j * s j

/-- Bei gleichen Vorzeichen haben beide Abfragen denselben Zusatz. -/
theorem gemeinsam (T : Finset J) (h : ∀ j ∈ T, u j = v j) :
    zusatz q B u T = zusatz q B v T := by
  apply sum_congr rfl
  intro j hj
  rw [h j hj]

theorem abstand (a b : ℤ) (T : Finset J) (h : ∀ j ∈ T, u j = v j) :
    (a + zusatz q B u T) - (b + zusatz q B v T) = a - b := by
  rw [gemeinsam q B u v T h, add_sub_add_right_eq_sub]

/-- Nur ungleiche Vorzeichen können den bisherigen Abstand verändern.
Einseitige Nullen sind in dieser Gruppe enthalten. -/
theorem differenz (a b : ℤ) (T : Finset J) :
    (a + zusatz q B u T) - (b + zusatz q B v T) =
      a - b + ∑ j ∈ T with u j ≠ v j, (q j : ℤ) * B j * (u j - v j) := by
  rw [add_sub_add_comm, zusatz, zusatz, ← sum_sub_distrib, sum_filter]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : u j = v j <;> simp [h, mul_sub]

/-- Entgegengesetzte Vorzeichen verschieben die Summe nicht.
Auch zwei Nullen erfüllen die Voraussetzung. -/
theorem entgegengesetzt (a b : ℤ) (T : Finset J) (h : ∀ j ∈ T, u j = -v j) :
    (a + zusatz q B u T) + (b + zusatz q B v T) = a + b := by
  rw [add_add_add_comm, zusatz, zusatz, ← sum_add_distrib]
  have null : (∑ j ∈ T, ((q j : ℤ) * B j * u j + (q j : ℤ) * B j * v j)) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [h j hj, mul_neg, neg_add_cancel]
  rw [null, add_zero]

/-- Gleichheit mit null zählt bereits zur langsamen Rate. Der stärker
negative Anfangsstrom bestimmt den kleinsten gemeinsamen Zuschlag. -/
theorem schwelle (a b g : ℤ) :
    (a < 0 ∧ b < 0 ∧ 0 ≤ a + g ∧ 0 ≤ b + g) ↔
      max a b < 0 ∧ max (-a) (-b) ≤ g := by
  omega

theorem beide (a b : ℤ) (ha : a < 0) (hb : b < 0)
    (T : Finset J) (h : ∀ j ∈ T, u j = v j) :
    (0 ≤ a + zusatz q B u T ∧ 0 ≤ b + zusatz q B v T) ↔
      max (-a) (-b) ≤ zusatz q B u T := by
  rw [← gemeinsam q B u v T h]
  simpa [ha, hb, max_lt_iff] using schwelle a b (zusatz q B u T)

/-- Ein Kontakt mit q = 2 und B = 3 hebt beide negativen Ströme
auf oder über null und erhält dabei ihren Abstand. -/
theorem beispiel :
    let g := zusatz (fun _ : Fin 1 => 2) (fun _ => 3) (fun _ => 1) univ
    (-6 + g) = 0 ∧ (-2 + g) = 4 ∧ (-6 + g) - (-2 + g) = -4 := by
  norm_num [zusatz]

/-- Bei nur einer Null ändert sich außer der Differenz auch die Summe. -/
theorem einseitig :
    let x := zusatz (fun _ : Fin 1 => 2) (fun _ => 3) (fun _ => 1) univ
    let y := zusatz (fun _ : Fin 1 => 2) (fun _ => 3) (fun _ => 0) univ
    x - y = 6 ∧ x + y = 6 := by
  norm_num [zusatz]

end Research.ConfirmationPair
