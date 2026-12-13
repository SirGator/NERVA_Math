import Mathlib

/-!
H202. Jede Wiederholung ist eine tatsächlich empfangene Kopie
derselben eigenen Taste mit derselben aktiven Mustermenge. Die
Plastizität ist dabei eingeschaltet. Der Vergleich betrifft eine
lokale Zelle, ihre Gewichte und ihre leitenden Kontakte. Ob das
gezeigte Muster der realen Tastenwirkung entspricht, ist eine
externe Feststellung. Es folgt keine Aussage über spätere Tasten.
-/
namespace Research.ContactSpoof
open Finset

inductive Regel
  | basis
  | vorlaeufig
  deriving DecidableEq

@[ext] structure Zustand (I : Type) where
  w : I → ℕ
  leitet : Finset I

variable {I : Type} [Fintype I] [DecidableEq I]

def begrenzt (s : Zustand I) := ∀ i, s.w i ≤ 4
def voll (X : Finset I) : Zustand I := ⟨fun i => if i ∈ X then 4 else 0, X⟩

omit [Fintype I] in
private theorem voll_begrenzt (X : Finset I) : begrenzt (voll X) := by
  intro i
  by_cases h : i ∈ X <;> simp [voll, h]

def gewicht (s : Zustand I) (X : Finset I) (i : I) :=
  if i ∈ X then min 4 (s.w i + 1) else s.w i - 1

/-- In der Basis leitet jedes positive Gewicht. In H201 gilt dies
nur, wenn vor dem Schritt kein Kontakt derselben Zelle Gewicht zwei
oder mehr hat. Sonst behält Gewicht eins den alten Schaltzustand. -/
def schritt (r : Regel) (s : Zustand I) (X : Finset I) : Zustand I :=
  let w := gewicht s X
  ⟨w, univ.filter fun i => 2 ≤ w i ∨ (1 ≤ w i ∧
    (r = .basis ∨ (¬ ∃ j, 2 ≤ s.w j) ∨ i ∈ s.leitet))⟩

def lauf (r : Regel) (s : Zustand I) (X : Finset I) : ℕ → Zustand I
  | 0 => s
  | n+1 => schritt r (lauf r s X n) X

theorem schalter (r : Regel) (s : Zustand I) (X : Finset I) (n : ℕ) (i : I) :
    i ∈ (lauf r s X (n+1)).leitet ↔
      2 ≤ (lauf r s X (n+1)).w i ∨
      (1 ≤ (lauf r s X (n+1)).w i ∧ (r = .basis ∨
        (¬ ∃ j, 2 ≤ (lauf r s X n).w j) ∨ i ∈ (lauf r s X n).leitet)) := by
  rw [lauf, schritt]
  dsimp only
  rw [mem_filter, and_iff_right (mem_univ i)]

/-- Die Schranke an den alten Gewichten genügt. Die folgenden
Resultate ab zwei Schritten benötigen keine weiteren Annahmen an
die anfänglichen Schaltzustände. -/
theorem zaehler (r : Regel) (s : Zustand I) (hs : begrenzt s)
    (X : Finset I) (n : ℕ) (i : I) :
    (lauf r s X n).w i = if i ∈ X then min 4 (s.w i + n) else s.w i - n := by
  induction n with
  | zero => simp [lauf, min_eq_right (hs i)]
  | succ n ih =>
    change gewicht (lauf r s X n) X i = _
    rw [gewicht, ih]
    split <;> omega

private theorem stark (r : Regel) (s : Zustand I) (X : Finset I)
    (m : ℕ) (hm : 0 < m) (i : I) (hi : 2 ≤ (lauf r s X m).w i) :
    i ∈ (lauf r s X m).leitet := by
  cases m with
  | zero => contradiction
  | succ n => exact (schalter r s X n i).mpr (Or.inl hi)

/-- Ab der zweiten Kopie leiten alle Elemente von X. Außerhalb
von X leiten genau die noch nicht auf null gesunkenen Altgewichte.
War nach dem Abbau noch eins übrig, lag vorher mindestens zwei vor. -/
theorem leitung (r : Regel) (s : Zustand I) (hs : begrenzt s)
    (X : Finset I) (n : ℕ) (hn : 2 ≤ n) (i : I) :
    i ∈ (lauf r s X n).leitet ↔ i ∈ X ∨ n < s.w i := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [schalter, zaehler r s hs]
    by_cases hi : i ∈ X
    · simp [hi]
      omega
    · rw [ite_eq_right hi]
      constructor
      · rintro (h | ⟨h, _⟩) <;> exact Or.inr (by omega)
      · intro h
        have h₀ := h.resolve_left hi
        refine Or.inr ⟨by omega, Or.inr (Or.inr (stark r s X n (by omega) i ?_))⟩
        rw [zaehler r s hs, ite_eq_right hi]
        omega

theorem vier (r : Regel) (s : Zustand I) (hs : begrenzt s) (X : Finset I)
    (n : ℕ) (hn : 4 ≤ n) : lauf r s X n = voll X := by
  ext i
  · have := hs i
    rw [zaehler r s hs, voll]
    dsimp only
    split <;> omega
  · have := hs i
    change _ ↔ i ∈ X
    rw [leitung r s hs X n (by omega)]
    exact or_iff_left (by omega)

/-- Y ist die echte Wirkung, X die irreführende Rückmeldung. Für
die Löschung der falschen Kontakte ist keine Trennung der beiden
Mustermengen nötig. Der Endzustand entspricht vier echten Kopien
aus dem ursprünglichen Anfangszustand. -/
theorem korrektur (r : Regel) (s : Zustand I) (hs : begrenzt s) (X Y : Finset I) :
    lauf r s X 4 = voll X ∧
    lauf r (lauf r s X 4) Y 4 = voll Y ∧
    lauf r (lauf r s X 4) Y 4 = lauf r s Y 4 := by
  rw [vier r s hs X 4 le_rfl, vier r (voll X) (voll_begrenzt X) Y 4 le_rfl,
    vier r s hs Y 4 le_rfl]
  exact ⟨rfl, rfl, rfl⟩

/-- Die vierte Kopie ist im ungünstigsten Fall auch für die
Leitung nötig. Ein vorher gesättigter fremder Kontakt leitet
nach drei Kopien weiterhin mit Gewicht eins. -/
theorem drei (r : Regel) (X Y : Finset I) (i : I) (hi : i ∈ Y \ X) :
    (lauf r (voll Y) X 3).w i = 1 ∧ i ∈ (lauf r (voll Y) X 3).leitet ∧
      (lauf r (voll Y) X 3).leitet ≠ X := by
  obtain ⟨hy, hx⟩ := mem_sdiff.mp hi
  have h := voll_begrenzt Y
  have ha : i ∈ (lauf r (voll Y) X 3).leitet := by
    rw [leitung r _ h X 3 (by decide)]
    simp [voll, hy]
  refine ⟨?_, ha, fun he => hx (he ▸ ha)⟩
  rw [zaehler r _ h]
  simp [voll, hx, hy]

/-- Aus leerem Zustand reicht bereits eine Kopie für die Leitung.
Die zweite bringt die betroffenen Gewichte erstmals auf zwei. -/
theorem leer (r : Regel) (X : Finset I) :
    (lauf r (voll ∅) X 1).leitet = X ∧ (lauf r (voll ∅) X 2).leitet = X ∧
      ∀ i ∈ X, (lauf r (voll ∅) X 1).w i = 1 ∧ (lauf r (voll ∅) X 2).w i = 2 := by
  have h := voll_begrenzt (∅ : Finset I)
  refine ⟨?_, ?_, ?_⟩
  · ext i
    rw [schalter, zaehler r _ h]
    by_cases hi : i ∈ X <;> simp [lauf, voll, hi]
  · ext i
    rw [leitung r _ h X 2 le_rfl]
    simp [voll]
  · intro i hi
    rw [zaehler r _ h, zaehler r _ h]
    simp [voll, hi]

/-- Mit einem anderen starken Kontakt reichen zwei Kopien zur
Aufnahme eines neuen Musters in H201, die erste kann noch scheitern. -/
theorem zwei (X Y : Finset I) (h : Y.Nonempty) (i : I) (hi : i ∈ X \ Y) :
    i ∉ (lauf .vorlaeufig (voll Y) X 1).leitet ∧
    i ∈ (lauf .vorlaeufig (voll Y) X 2).leitet := by
  obtain ⟨hx, hy⟩ := mem_sdiff.mp hi
  obtain ⟨j, hj⟩ := h
  have hb := voll_begrenzt Y
  have stark₀ : ∃ k, 2 ≤ (lauf .vorlaeufig (voll Y) X 0).w k := by
    exact ⟨j, by simp [lauf, voll, hj]⟩
  rw [schalter, zaehler _ _ hb, leitung _ _ hb X 2 le_rfl]
  simp only [stark₀, not_true_eq_false]
  simp [lauf, voll, hx, hy]

section Wahrheit

variable {S O : Type}

/-- Ein externes Prüfprotokoll darf neben jeder Beobachtung ein
Wahrheitsbit führen. Der deterministische Lerner erhält nur die
Beobachtungen. Die Spur enthält Anfang und alle Folgezustände. -/
def spur (f : S → O → S) (s : S) (xs : List (O × Bool)) :=
  (xs.map Prod.fst).scanl f s

theorem ununterscheidbar (f : S → O → S) (s : S) (xs ys : List (O × Bool))
    (sicht : xs.map Prod.fst = ys.map Prod.fst)
    (anders : xs.map Prod.snd ≠ ys.map Prod.snd) :
    spur f s xs = spur f s ys ∧
    ¬ ∃ lesen : List O → List S → List Bool,
        lesen (xs.map Prod.fst) (spur f s xs) = xs.map Prod.snd ∧
        lesen (ys.map Prod.fst) (spur f s ys) = ys.map Prod.snd := by
  have gleich : spur f s xs = spur f s ys := by rw [spur, sicht, spur]
  refine ⟨gleich, ?_⟩
  rintro ⟨lesen, hx, hy⟩
  rw [sicht, gleich, hy] at hx
  exact anders hx.symm

end Wahrheit
end Research.ContactSpoof
