import Mathlib

/-!
H214. Betrachtet wird eine lokale H210-Zelle für eine feste Taste.
Eine Beobachtung zählt hier nur mit eigener Tastenkopie, bei
freigegebenem Lernen und nichtleerer Menge aktiver Änderungsmuster.
Die Spur hält die letzte solche Menge fest, selbst wenn sich die
Kontakte bei dieser Beobachtung nicht geändert haben.

Die Menge Y beschreibt nur für die Prüfung eine korrekte Zuordnung.
Die Zelle erhält kein Urteil darüber. Das Speichern einer Menge in
der Leitung allein garantiert weder einen Impuls noch eine Taste.
-/
namespace Research.RepeatEvidence
open Finset
open scoped symmDiff

structure Kontakte (I : Type) where
  w : I → ℕ
  leitet : Finset I

structure Zustand (I : Type) where
  kontakt : Kontakte I
  spur : Finset I

structure Eingang (I : Type) where
  muster : Finset I
  kopie : Bool
  lernen : Bool

variable {I : Type} [DecidableEq I]

def anfang : Zustand I := ⟨⟨fun _ => 0, ∅⟩, ∅⟩

def stufe (Y : Finset I) (n : ℕ) : Kontakte I :=
  ⟨fun i => if i ∈ Y then n else 0, Y⟩

def gueltig (k : Kontakte I) :=
  ∀ i, k.w i ≤ 4 ∧ (i ∈ k.leitet → 1 ≤ k.w i) ∧ (2 ≤ k.w i → i ∈ k.leitet)

def gewicht (k : Kontakte I) (A : Finset I) (i : I) :=
  if i ∈ A then min 4 (k.w i + 1) else k.w i - 1

def sichtbar (x : Eingang I) : Option (Finset I) :=
  if x.kopie = true ∧ x.lernen = true ∧ x.muster.Nonempty then some x.muster else none

variable [Fintype I]

/-- Die Abfrage auf Gewicht zwei erfolgt an den alten Kontakten. -/
def h210 (k : Kontakte I) (A : Finset I) : Kontakte I :=
  let w := gewicht k A
  ⟨w, univ.filter fun i => 2 ≤ w i ∨ (1 ≤ w i ∧
    ((¬ ∃ j, 2 ≤ k.w j) ∨ i ∈ k.leitet))⟩

/-- Eine eigene Kopie bei eingeschaltetem Lernen. -/
def kopie (s : Zustand I) (A : Finset I) : Zustand I :=
  if A.Nonempty then
    ⟨if A = s.spur ∨ A = s.kontakt.leitet then h210 s.kontakt A else s.kontakt, A⟩
  else s

def schritt (s : Zustand I) (x : Eingang I) : Zustand I :=
  match sichtbar x with
  | none => s
  | some A => kopie s A

theorem passiv (s : Zustand I) (x : Eingang I)
    (h : x.kopie = false ∨ x.lernen = false ∨ x.muster = ∅) : schritt s x = s := by
  rcases h with h | h | h <;> simp [schritt, sichtbar, h]

theorem aktiv (s : Zustand I) (x : Eingang I)
    (hk : x.kopie = true) (hl : x.lernen = true) (ha : x.muster.Nonempty) :
    schritt s x = kopie s x.muster := by
  simp [schritt, sichtbar, hk, hl, ha]

/-- Auch beliebig viele passive Fenster lassen die Spur stehen. -/
theorem auslassen (s : Zustand I) (xs : List (Eingang I)) :
    xs.foldl schritt s = (xs.filterMap sichtbar).foldl kopie s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases h : sichtbar x <;> simp [schritt, h, ih]

theorem letzte (s : Zustand I) (A : Finset I) (ha : A.Nonempty) :
    (kopie s A).spur = A := by simp [kopie, ha]

theorem abweichung (s : Zustand I) (A : Finset I) (ha : A.Nonempty)
    (hp : A ≠ s.spur) (hl : A ≠ s.kontakt.leitet) :
    kopie s A = ⟨s.kontakt,A⟩ := by
  simp [kopie, ha, hp, hl]

theorem einzeln (s : Zustand I) (A : Finset I) (ha : A.Nonempty)
    (hp : s.spur = ∅ ∨ s.spur = s.kontakt.leitet) (hl : A ≠ s.kontakt.leitet) :
    kopie s A = ⟨s.kontakt,A⟩ := by
  apply abweichung s A ha _ hl
  rcases hp with hp | hp
  · rw [hp]
    exact ha.ne_empty
  · rwa [hp]

theorem bestaetigt (s : Zustand I) (A : Finset I) (ha : A.Nonempty)
    (h : A = s.spur ∨ A = s.kontakt.leitet) : kopie s A = ⟨h210 s.kontakt A,A⟩ := by
  simp [kopie, ha, h]

theorem gueltig_update (k : Kontakte I) (hk : gueltig k) (A : Finset I) :
    gueltig (h210 k A) := by
  intro i
  have := (hk i).1
  simp only [h210]
  rw [mem_filter, and_iff_right (mem_univ i)]
  unfold gewicht
  split <;> omega

theorem invariant (s : Zustand I) (hs : gueltig s.kontakt) (A : Finset I) :
    gueltig (kopie s A).kontakt := by
  by_cases ha : A.Nonempty
  · by_cases h : A = s.spur ∨ A = s.kontakt.leitet
    · rw [bestaetigt s A ha h]
      exact gueltig_update _ hs A
    · simp [kopie, ha, h, hs]
  · simp [kopie, ha, hs]

theorem passend (k : Kontakte I) (hk : gueltig k) (Y : Finset I) (hy : k.leitet = Y) :
    (h210 k Y).leitet = Y := by
  ext i
  obtain ⟨_,h₁,h₂⟩ := hk i
  rw [hy] at h₁ h₂
  by_cases h : i ∈ Y <;> simp [h210, gewicht, h, hy] at h₁ h₂ ⊢
  omega

/-- Bei aufeinanderfolgenden gültigen Beobachtungen ist nur die
unmittelbare Wiederholung einer Abweichung ausgeschlossen. Ein
passendes Y zwischen zwei Störungen reicht also immer aus. -/
def getrennt (Y P : Finset I) : List (Finset I) → Prop
  | [] => True
  | A :: xs => A.Nonempty ∧ (A = Y ∨ A ≠ P) ∧ getrennt Y A xs

theorem schutz (s : Zustand I) (Y : Finset I) (xs : List (Finset I))
    (hs : gueltig s.kontakt) (hy : s.kontakt.leitet = Y) (hx : getrennt Y s.spur xs) :
    (xs.foldl kopie s).kontakt.leitet = Y := by
  induction xs generalizing s with
  | nil => exact hy
  | cons A xs ih =>
    obtain ⟨ha,hp,hr⟩ := hx
    rw [List.foldl_cons]
    apply ih _ (invariant s hs A)
    · by_cases h : A = Y
      · subst A
        rw [bestaetigt s Y ha (Or.inr hy.symm)]
        exact passend _ hs Y hy
      · rw [abweichung s A ha (hp.resolve_left h) (by rwa [hy])]
        exact hy
    · rwa [letzte s A ha]

theorem schutz_mit_pausen (s : Zustand I) (Y : Finset I) (xs : List (Eingang I))
    (hs : gueltig s.kontakt) (hy : s.kontakt.leitet = Y)
    (hx : getrennt Y s.spur (xs.filterMap sichtbar)) :
    (xs.foldl schritt s).kontakt.leitet = Y := by
  rw [auslassen]
  exact schutz _ Y _ hs hy hx

theorem aus_leere (A : Finset I) (ha : A.Nonempty) :
    kopie anfang A = ⟨anfang.kontakt,A⟩ ∧
      kopie (kopie anfang A) A = ⟨stufe A 1,A⟩ := by
  have h : kopie anfang A = ⟨anfang.kontakt,A⟩ :=
    abweichung _ _ ha ha.ne_empty ha.ne_empty
  have neu : h210 anfang.kontakt A = stufe A 1 := by
    have hw : gewicht anfang.kontakt A = (stufe A 1).w := by
      funext i
      by_cases hi : i ∈ A <;> simp [gewicht, anfang, stufe, hi]
    simp only [h210, hw]
    congr 1
    ext i
    by_cases hi : i ∈ A <;> simp [anfang, stufe, hi]
  refine ⟨h,?_⟩
  rw [h, bestaetigt _ A ha (Or.inl rfl)]
  exact congrArg (fun k => Zustand.mk k A) neu

omit [Fintype I] in
theorem kleine_menge (A : Finset I) (ha : A.card < 8) :
    (A.card : ℤ) - 16 * ((A ∆ (stufe A 1).leitet).card : ℤ) < 8 := by
  simp [stufe]
  omega

/-- Die zweite falsche Beobachtung verdrängt die vorläufige Leitung
auch dann, wenn A einige Merkmale der ursprünglichen Wirkung Y teilt. -/
theorem doppelfehler (A Y : Finset I) (ha : A.Nonempty) (h : A ≠ Y) :
    let s : Zustand I := ⟨stufe Y 1,Y⟩
    (kopie s A).kontakt = stufe Y 1 ∧ (kopie (kopie s A) A).kontakt.leitet = A := by
  dsimp only
  rw [abweichung _ A ha h h, bestaetigt _ A ha (Or.inl rfl)]
  refine ⟨rfl,?_⟩
  have schwach : ¬ ∃ j, 2 ≤ (stufe Y 1).w j := by
    rintro ⟨j,hj⟩
    simp only [stufe] at hj
    split at hj <;> omega
  change (h210 (stufe Y 1) A).leitet = A
  ext i
  simp only [h210, mem_filter, schwach]
  by_cases a : i ∈ A <;> by_cases y : i ∈ Y <;> simp [gewicht, stufe, a, y]

def paare (A B : Finset I) : ℕ → List (Finset I)
  | 0 => []
  | n+1 => A :: B :: paare A B n

/-- Ab leerer Leitung lernt die Zelle bei dauerndem Wechsel zweier
verschiedener, nichtleerer Mengen keine davon. Auch beim Abbruch
direkt nach A bleiben alle Kontakte leer. -/
theorem wechsel (A B : Finset I) (ha : A.Nonempty) (hb : B.Nonempty) (h : A ≠ B) (n : ℕ) :
    let s := (paare A B n).foldl kopie anfang
    s.kontakt = anfang.kontakt ∧ kopie s A = ⟨anfang.kontakt,A⟩ := by
  have pair (P : Finset I) (hp : A ≠ P) :
      ((paare A B n).foldl kopie ⟨anfang.kontakt,P⟩).kontakt = anfang.kontakt ∧
      kopie ((paare A B n).foldl kopie ⟨anfang.kontakt,P⟩) A = ⟨anfang.kontakt,A⟩ := by
    induction n generalizing P with
    | zero => exact ⟨rfl,abweichung _ A ha hp ha.ne_empty⟩
    | succ n ih =>
      rw [paare, List.foldl_cons, abweichung _ A ha hp ha.ne_empty,
        List.foldl_cons, abweichung _ B hb h.symm hb.ne_empty]
      exact ih B h
  exact pair ∅ ha.ne_empty

def wieder (s : Zustand I) (A : Finset I) : ℕ → Zustand I
  | 0 => s
  | n+1 => kopie (wieder s A n) A

/-- Ab der zweiten identischen Menge ist die Bedingung immer erfüllt. -/
theorem ab_zwei (s : Zustand I) (A : Finset I) (ha : A.Nonempty) (n : ℕ) :
    wieder s A (n+2) = ⟨h210 (wieder s A (n+1)).kontakt A,A⟩ := by
  rw [wieder]
  apply bestaetigt _ A ha
  exact Or.inl (letzte _ A ha).symm

theorem zaehler (s : Zustand I) (A : Finset I) (ha : A.Nonempty)
    (hs : gueltig s.kontakt) (n : ℕ) (i : I) :
    (wieder s A (n+1)).kontakt.w i =
      if i ∈ A then min 4 ((kopie s A).kontakt.w i + n) else (kopie s A).kontakt.w i - n := by
  induction n with
  | zero =>
    have h := (invariant s hs A i).1
    simp [wieder, min_eq_right h]
  | succ n ih =>
    rw [ab_zwei _ _ ha]
    change gewicht (wieder s A (n+1)).kontakt A i = _
    rw [gewicht, ih]
    split <;> omega

theorem fuenf (s : Zustand I) (A : Finset I) (ha : A.Nonempty)
    (hs : gueltig s.kontakt) (n : ℕ) (hn : 5 ≤ n) :
    wieder s A n = ⟨stufe A 4,A⟩ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 5+m = (m+3)+2 by omega, ab_zwei _ _ ha]
  have hw : gewicht (wieder s A (m+3+1)).kontakt A = (stufe A 4).w := by
    funext i
    have h := zaehler s A ha hs (m+4) i
    rw [ab_zwei _ _ ha (m+3)] at h
    change gewicht (wieder s A (m+3+1)).kontakt A i = _ at h
    have := (invariant s hs A i).1
    rw [h]
    by_cases hi : i ∈ A <;> simp [stufe, hi] <;> omega
  simp only [h210, hw]
  congr 2
  ext i
  by_cases hi : i ∈ A <;> simp [stufe, hi]

omit [Fintype I] in
theorem voll_gueltig (Y : Finset I) : gueltig (stufe Y 4) := by
  intro i
  by_cases h : i ∈ Y <;> simp [stufe, h]

/-- Die fünfte Kopie kann auch für die Leitung nötig sein. Im ersten
Schritt wechselt nur die Spur. Nach drei Absenkungen ist ein alter
Kontakt mit Gewicht vier noch bei eins und weiterhin leitend. -/
theorem vier_zu_wenig (A Y : Finset I) (ha : A.Nonempty) (i : I) (hi : i ∈ Y \ A) :
    let s : Zustand I := ⟨stufe Y 4,Y⟩
    (wieder s A 4).kontakt.w i = 1 ∧ i ∈ (wieder s A 4).kontakt.leitet ∧
      (wieder s A 4).kontakt.leitet ≠ A := by
  let s : Zustand I := ⟨stufe Y 4,Y⟩
  obtain ⟨hy,hx⟩ := mem_sdiff.mp hi
  have h : A ≠ Y := fun e => hx (e.symm ▸ hy)
  have hw (n : ℕ) : (wieder s A (n+1)).kontakt.w i = 4 - n := by
    rw [zaehler s A ha (voll_gueltig Y), abweichung s A ha h h]
    simp [s, stufe, hx, hy]
  have h₃ : i ∈ (wieder s A 3).kontakt.leitet := by
    have a : gewicht (wieder s A 2).kontakt A i = 2 := by
      rw [gewicht, ite_eq_right hx, hw 1]
    rw [ab_zwei _ _ ha 1]
    simp [h210, a]
  have h₄ : i ∈ (wieder s A 4).kontakt.leitet := by
    have a : gewicht (wieder s A 3).kontakt A i = 1 := by
      rw [gewicht, ite_eq_right hx, hw 2]
    rw [ab_zwei _ _ ha 2]
    simp [h210, a, h₃]
  exact ⟨hw 3,h₄, fun e => hx (e ▸ h₄)⟩

/-- Dieselbe endliche Grenze gilt für das Einprägen einer falschen
Zuordnung und für ihre anschließende Korrektur. -/
theorem korrektur (s : Zustand I) (hs : gueltig s.kontakt) (A Y : Finset I)
    (ha : A.Nonempty) (hy : Y.Nonempty) :
    wieder (wieder s A 5) Y 5 = ⟨stufe Y 4,Y⟩ := by
  rw [fuenf _ _ ha hs 5 le_rfl]
  exact fuenf _ _ hy (voll_gueltig A) 5 le_rfl

end Research.RepeatEvidence
