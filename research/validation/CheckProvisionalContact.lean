import Mathlib

/-!
H201. Eine lokale Zelle hat endlich viele Musterkontakte. Die
Schaltregel liest vor jeder Aktualisierung die alten Gewichte an
dieser Zelle. Jede angegebene Mustermenge steht für eine tatsächlich
eingetroffene Kopie derselben eigenen Taste. Eine leere Menge mit
Kopie ist daher von einem Fenster ohne Kopie zu unterscheiden.
Die Ergebnisse betreffen die leitenden Kontakte direkt nach dem
Lernen. Sie setzen weder eine Bewertung noch eine Motorwahl voraus.
-/
namespace Research.ProvisionalContact
open Finset

structure Zustand (I : Type) where
  w : I → ℕ
  leitet : Finset I

variable {I : Type} [Fintype I] [DecidableEq I]

def start : Zustand I := ⟨fun _ => 0, ∅⟩

def basis (w : I → ℕ) (X : Finset I) (i : I) :=
  if i ∈ X then min 4 (w i + 1) else w i - 1

abbrev bestaetigt (s : Zustand I) := ∃ i, 2 ≤ s.w i

def lernen (s : Zustand I) (X : Finset I) : Zustand I :=
  let w := basis s.w X
  ⟨w, univ.filter fun i =>
    2 ≤ w i ∨ (1 ≤ w i ∧ (¬ bestaetigt s ∨ i ∈ s.leitet))⟩

def schritt (s : Zustand I) : Option (Finset I) → Zustand I
  | none => s
  | some X => lernen s X

def lauf (xs : List (Finset I)) := xs.foldl lernen start

theorem passiv (s : Zustand I) : schritt s none = s := rfl

theorem auslassen (xs : List (Option (Finset I))) (s : Zustand I) :
    xs.foldl schritt s = (xs.filterMap id).foldl lernen s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [schritt, ih]

def gueltig (s : Zustand I) :=
  ∀ i, s.w i ≤ 4 ∧ (i ∈ s.leitet → 1 ≤ s.w i) ∧ (2 ≤ s.w i → i ∈ s.leitet)

theorem erhaltung (s : Zustand I) (hs : gueltig s) (X : Finset I) :
    gueltig (lernen s X) := by
  intro i
  have h := (hs i).1
  simp only [lernen]
  rw [mem_filter, and_iff_right (mem_univ i)]
  unfold basis
  split <;> omega

theorem folge (s : Zustand I) (hs : gueltig s) (xs : List (Finset I)) :
    gueltig (xs.foldl lernen s) ∧ (xs.foldl lernen s).w = xs.foldl basis s.w := by
  induction xs generalizing s with
  | nil => exact ⟨hs, rfl⟩
  | cons X xs ih => exact ih _ (erhaltung s hs X)

theorem invariant (xs : List (Finset I)) : gueltig (lauf xs) :=
  (folge start (by simp [gueltig, start]) xs).1

/-- Ein bisher starker Kontakt übersteht einen fehlenden Treffer.
Ein schwacher positiver Kontakt braucht einen Treffer. Ein bisher
leerer Kontakt leitet beim ersten Treffer genau dann, wenn vorher an
der gesamten Zelle kein Kontakt Gewicht zwei erreicht hatte. -/
theorem leitungsregel (xs : List (Finset I)) (X : Finset I) (i : I) :
    i ∈ (lernen (lauf xs) X).leitet ↔
      2 ≤ (lauf xs).w i ∨
      (i ∈ X ∧ (1 ≤ (lauf xs).w i ∨ ¬ bestaetigt (lauf xs))) := by
  obtain ⟨_, hp, hs⟩ := invariant xs i
  simp only [lernen]
  rw [mem_filter, and_iff_right (mem_univ i)]
  unfold basis
  by_cases hx : i ∈ X <;> by_cases he : bestaetigt (lauf xs) <;>
    by_cases hi : i ∈ (lauf xs).leitet <;> simp [hx, he, hi] at hp hs ⊢ <;> omega

theorem einzel (A : Finset I) : (lauf [A]).leitet = A := by
  ext i
  change i ∈ (lernen (lauf []) A).leitet ↔ _
  rw [leitungsregel]
  simp [lauf, start, bestaetigt]

private theorem doppelt (A : Finset I) :
    bestaetigt (lauf [A, A]) ↔ A.Nonempty := by
  apply exists_congr
  intro i
  by_cases ha : i ∈ A <;> simp [lauf, lernen, basis, start, ha]

/-- A muss mindestens einen Kontakt enthalten, um vor B den
vorläufigen Modus zu verlassen. Überlappungen sind erlaubt. -/
theorem schutz (A B : Finset I) (h : A.Nonempty) :
    (lauf [A, A, B]).leitet = A := by
  ext i
  change i ∈ (lernen (lauf [A, A]) B).leitet ↔ _
  rw [leitungsregel, doppelt]
  by_cases ha : i ∈ A <;> simp [lauf, lernen, basis, start, ha, h]

theorem leer (B : Finset I) : (lauf [∅, ∅, B]).leitet = B := by
  ext i
  change i ∈ (lernen (lauf [∅, ∅]) B).leitet ↔ _
  rw [leitungsregel, doppelt]
  simp [lauf, lernen, basis, start]

theorem vor_c (A B : Finset I) :
    bestaetigt (lauf [A, A, B]) ↔ (A ∩ B).Nonempty := by
  apply exists_congr
  intro i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [lauf, lernen, basis, start, ha, hb]

/-- Nach A A B haben die gemeinsamen Kontakte Gewicht drei, alle
übrigen aus A oder B Gewicht eins. Ohne gemeinsames Merkmal darf
jedes neue Merkmal aus C sofort leiten. -/
theorem vierte (A B C : Finset I) :
    (lauf [A, A, B, C]).leitet =
      if (A ∩ B).Nonempty then (A ∩ B) ∪ (C ∩ (A ∪ B)) else C := by
  ext i
  change i ∈ (lernen (lauf [A, A, B]) C).leitet ↔ _
  rw [leitungsregel, vor_c]
  split
  next h =>
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
      simp [lauf, lernen, basis, start, ha, hb, h]
  next h =>
    have hn : i ∈ A → i ∉ B := fun ha hb => h ⟨i, mem_inter.mpr ⟨ha, hb⟩⟩
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
      simp [lauf, lernen, basis, start, ha, hb, h] at hn ⊢

theorem wechsel (A B : Finset I) : (lauf [A, A, B, B]).leitet = B := by
  rw [vierte]
  split
  · ext i
    simp only [mem_union, mem_inter]
    tauto
  · rfl

/-- In der strengen Abwechslung genügt ein gemeinsames Merkmal,
damit im vierten Bild nur der gemeinsame Teil leitet. Ohne ihn
bleibt die vorläufige Leitung für das ganze aktuelle Bild offen. -/
theorem abwechselnd (A B : Finset I) :
    (lauf [A, B, A, B]).leitet =
      if (A ∩ B).Nonempty then A ∩ B else B := by
  have alt : bestaetigt (lauf [A, B, A]) ↔ (A ∩ B).Nonempty := by
    apply exists_congr
    intro i
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
      simp [lauf, lernen, basis, start, ha, hb]
  ext i
  change i ∈ (lernen (lauf [A, B, A]) B).leitet ↔ _
  rw [leitungsregel, alt]
  split
  next h =>
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
      simp [lauf, lernen, basis, start, ha, hb, h]
  next h =>
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
      simp [lauf, lernen, basis, start, ha, hb, h]

theorem anfang (A B : Finset I) : (lauf [A, A, B, A, B, A]).leitet = A := by
  ext i
  change i ∈ (lernen (lauf [A, A, B, A, B]) A).leitet ↔ _
  rw [leitungsregel]
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [lauf, lernen, basis, start, ha, hb]

theorem neu (A B C : Finset I) (i : I) (hc : i ∈ C) (h : i ∉ A ∪ B) :
    (lauf [A, A, B, C]).w i = 1 ∧
      (i ∈ (lauf [A, A, B, C]).leitet ↔ Disjoint A B) := by
  obtain ⟨ha, hb⟩ := not_or.mp (mt mem_union.mpr h)
  constructor
  · simp [lauf, lernen, basis, start, ha, hb, hc]
  · rw [vierte, disjoint_iff_inter_eq_empty]
    split
    next hne => simp [ha, hb, hne.ne_empty]
    next hne => simp [hc, not_nonempty_iff_eq_empty.mp hne]

/-- Drei einzelne Merkmale in der ersten Folge. In der zweiten
kommt ausschließlich Merkmal 3 in den ersten drei Bildern hinzu.
Merkmal 2 erreicht beide Male Gewicht eins und leitet nur im ersten
Fall. Die gemeinsame Spur 3 übersteht das vierte Bild. -/
theorem verdeckung :
    let a : Finset (Fin 4) := {0}
    let b : Finset (Fin 4) := {1}
    let c : Finset (Fin 4) := {2}
    let u := insert 3 a
    let v := insert 3 b
    (lauf [a, a, b, c]).w 2 = 1 ∧ (lauf [u, u, v, c]).w 2 = 1 ∧
    (lauf [a, a, b, c]).leitet = c ∧ (lauf [u, u, v, c]).leitet = {3} := by
  dsimp only
  rw [vierte, vierte]
  decide

end Research.ProvisionalContact
