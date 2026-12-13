import Mathlib

/-!
H219. Für eine zusätzliche Zelle enthält jedes Lernpaar die Menge
der Merkmale des vorherigen Bildes und die Menge der lokalen
Änderungsmerkmale beim nächsten Bild. Ein leerer zweiter Eintrag
bestätigt die Eingänge. Daraus folgt weder Gleichheit aller Pixel
noch eine bestimmte Ursache der Beobachtung.

Die Vorhersage liest nur die aktuellen Eingänge und die zuvor
gespeicherten Zähler. Die Aussagen betreffen diese Zelle allein.
-/
namespace Research.SensoryQuiet
open Finset

abbrev Paar (I J : Type) := Finset I × Finset J

structure Speicher (I : Type) where
  gesehen : I → ℕ
  bestaetigt : I → ℕ

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def anfang : Speicher I := ⟨fun _ => 0, fun _ => 0⟩

def gueltig (s : Speicher I) :=
  ∀ j, s.bestaetigt j ≤ s.gesehen j ∧ s.gesehen j ≤ 2

def schritt (s : Speicher I) (x : Paar I J) : Speicher I :=
  ⟨fun j => if j ∈ x.1 then min 2 (s.gesehen j + 1) else s.gesehen j,
   fun j => if j ∈ x.1 ∧ x.2 = ∅ then min 2 (s.bestaetigt j + 1) else s.bestaetigt j⟩

theorem erhaltung (s : Speicher I) (hs : gueltig s) (x : Paar I J) :
    gueltig (schritt s x) := by
  intro j
  obtain ⟨hu,ho⟩ := hs j
  by_cases hj : j ∈ x.1 <;> by_cases he : x.2 = ∅ <;>
    simp [schritt, hj, he] <;> omega

theorem invariant (xs : List (Paar I J)) : gueltig (xs.foldl schritt anfang) := by
  suffices ∀ s, gueltig s → gueltig (xs.foldl schritt s) from this anfang (by simp [gueltig, anfang])
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun s h => ih _ (erhaltung s h x)

theorem zaehler (s : Speicher I) (hs : gueltig s) (xs : List (Paar I J)) (j : I) :
    (xs.foldl schritt s).gesehen j =
      min 2 (s.gesehen j + xs.countP (fun x => decide (j ∈ x.1))) ∧
    (xs.foldl schritt s).bestaetigt j =
      min 2 (s.bestaetigt j + xs.countP (fun x => decide (j ∈ x.1 ∧ x.2 = ∅))) := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨hu,ho⟩ := hs j
    simp [min_eq_right ho, min_eq_right (hu.trans ho)]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih _ (erhaltung s hs x)
    rw [List.foldl_cons, a, b, List.countP_cons, List.countP_cons]
    by_cases hj : j ∈ x.1 <;> by_cases he : x.2 = ∅ <;>
      simp [schritt, hj, he] <;> omega

def vertraut (s : Speicher I) (X : Finset I) := X.filter fun j => 2 ≤ s.gesehen j

def erregend (s : Speicher I) (X : Finset I) :=
  (vertraut s X).filter fun j => 2 ≤ s.bestaetigt j

def hemmend (s : Speicher I) (X : Finset I) :=
  (vertraut s X).filter fun j => s.bestaetigt j < 2

def antwort (s : Speicher I) (X : Finset I) (t : ℕ) :=
  (erregend s X).Nonempty ∧ (hemmend s X).card ≤ t

theorem luecke (s : Speicher I) (X : Finset I) :
    (hemmend s X).card = (vertraut s X).card - (erregend s X).card := by
  have h : hemmend s X = vertraut s X \ erregend s X := by
    ext j
    by_cases hj : j ∈ vertraut s X <;> simp [hemmend, erregend, hj]
  rw [h, card_sdiff_of_subset (show erregend s X ⊆ vertraut s X from filter_subset _ _)]

omit [DecidableEq I] in
theorem gleich (s : Speicher I) (X Y : Finset I) (t : ℕ)
    (h : vertraut s X = vertraut s Y) : antwort s X t ↔ antwort s Y t := by
  simp only [antwort, erregend, hemmend, h]

omit [DecidableEq I] in
/-- Beim Weglassen vertrauter Merkmale kann die Zahl der Hemmungen
nicht steigen. Eine Erregung muss in der Teilmenge übrig sein. -/
theorem teilmenge (s : Speicher I) (X Y : Finset I) (t : ℕ)
    (h : vertraut s Y ⊆ vertraut s X) (hx : antwort s X t)
    (hy : (erregend s Y).Nonempty) : antwort s Y t := by
  have sub : hemmend s Y ⊆ hemmend s X := by
    intro j hj
    obtain ⟨a,b⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨h a,b⟩
  exact ⟨hy,(card_le_card sub).trans hx.2⟩

omit [DecidableEq I] in
theorem teilbild (s : Speicher I) (X Y : Finset I) (t : ℕ)
    (h : Y ⊆ X) (hx : antwort s X t) (hy : (erregend s Y).Nonempty) :
    antwort s Y t := by
  apply teilmenge s X Y t _ hx hy
  intro j hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨h a,b⟩

omit [DecidableEq I] in
/-- Bei mindestens einer Erregung in beiden Bildern ist genau
eine strikt kleinere Hemmungszahl im positiven Bild erforderlich. -/
theorem trennbar (s : Speicher I) (X Y : Finset I) :
    (∃ t, antwort s X t ∧ ¬ antwort s Y t) ↔
      (erregend s X).Nonempty ∧
        (¬ (erregend s Y).Nonempty ∨ (hemmend s X).card < (hemmend s Y).card) := by
  constructor
  · rintro ⟨t,⟨he,hx⟩,hy⟩
    refine ⟨he, or_iff_not_imp_left.mpr fun h => ?_⟩
    exact lt_of_le_of_lt hx (lt_of_not_ge fun h' => hy ⟨not_not.mp h,h'⟩)
  · rintro ⟨he,h⟩
    refine ⟨(hemmend s X).card,⟨he,le_rfl⟩,fun hy => ?_⟩
    exact h.elim (fun h₀ => h₀ hy.1) (fun h₀ => h₀.not_ge hy.2)

/-- Schon die einzelnen Zähler können nach der Sättigung bei
keiner Folge von leeren oder nichtleeren Änderungen mehr sinken. -/
theorem fest (s : Speicher I) (j : I) (h : s.gesehen j = 2 ∧ s.bestaetigt j = 2)
    (xs : List (Paar I J)) :
    (xs.foldl schritt s).gesehen j = 2 ∧ (xs.foldl schritt s).bestaetigt j = 2 := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    simp [schritt, h.1, h.2]

theorem zweimal (s : Speicher I) (xs : List (Paar I J)) (j : I)
    (h : 2 ≤ xs.countP (fun x => decide (j ∈ x.1 ∧ x.2 = ∅))) (hs : gueltig s) :
    (xs.foldl schritt s).gesehen j = 2 ∧ (xs.foldl schritt s).bestaetigt j = 2 := by
  have mehr : 2 ≤ xs.countP (fun x => decide (j ∈ x.1)) := by
    apply h.trans
    apply List.countP_mono_left
    intro x _ hx
    exact decide_eq_true (of_decide_eq_true hx).1
  obtain ⟨a,b⟩ := zaehler s hs xs j
  omega

omit [DecidableEq I] in
theorem voll (s : Speicher I) (X : Finset I) (hx : X.Nonempty)
    (h : ∀ j ∈ X, s.gesehen j = 2 ∧ s.bestaetigt j = 2) (t : ℕ) : antwort s X t := by
  obtain ⟨j,hj⟩ := hx
  have leer : hemmend s X = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro i hi
    have := (h i (mem_filter.mp hi).1).2
    omega
  exact ⟨⟨j,by simp [erregend, vertraut, hj, (h j hj).1, (h j hj).2]⟩,by simp [leer]⟩

/-- Zwei identische positive Beobachtungen reichen selbst bei
beliebig vielen anschließenden Gegenbeobachtungen. Die Vorhersage
bleibt auch für jede nichtleere Teilmenge erhalten. -/
theorem falsche_bestaetigung (X Y : Finset I) (hy : Y.Nonempty) (h : Y ⊆ X)
    (xs : List (Paar I J)) (t : ℕ) :
    antwort (((X,∅) :: (X,∅) :: xs).foldl schritt anfang) Y t := by
  apply voll _ Y hy
  intro j hj
  rw [List.foldl_cons, List.foldl_cons]
  apply fest
  simp [schritt, anfang, h hj]

theorem widerspruch (X : Finset I) (hx : X.Nonempty)
    (D : Finset J) (hd : D.Nonempty) (n t : ℕ) :
    let xs := List.replicate n (X,D)
    (∀ x ∈ xs, x.2 ≠ ∅) ∧
    antwort (((X,∅) :: (X,∅) :: xs).foldl schritt anfang) X t := by
  refine ⟨?_,falsche_bestaetigung X X hx Subset.rfl _ t⟩
  intro x hx'
  exact (List.mem_replicate.mp hx').2.symm ▸ hd.ne_empty

/-- Ein bisher unbekannter zweiter Eingang kann die Antwort auf
ein Bild mit zwei Merkmalen später dennoch hemmen. Das erste
Merkmal bleibt dabei vollständig bestätigt. -/
theorem neue_hemmung :
    let vorher : List (Paar Bool Bool) := [({true},∅),({true},∅)]
    let danach : List (Paar Bool Bool) :=
      [({true,false},{true}),({true,false},{true})]
    let s := vorher.foldl schritt anfang
    let r := danach.foldl schritt s
    antwort s {true,false} 0 ∧ r.bestaetigt true = 2 ∧
      ¬ antwort r {true,false} 0 ∧ antwort r {true,false} 1 := by
  unfold antwort
  decide

end Research.SensoryQuiet
