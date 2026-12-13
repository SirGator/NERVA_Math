import Mathlib

/-!
H210. Ein Index in I bezeichnet ein lokales Änderungsmerkmal samt
Vorzeichen. Ein einzelnes negatives Merkmal genügt ebenso wie ein
positives. Nur die leere Menge sperrt die sonst freigegebene
Aktualisierung der betroffenen Zelle. Die Kopie bleibt am Eingang.

Das Entfernen von Schritten bezieht sich nur auf die Kontaktentwicklung
bei vorgegebenen Eingaben. Es erlaubt keinen Zeitsprung im Gesamtnetz.
-/
namespace Research.EvidenceGate
open Finset
open scoped symmDiff

structure Zustand (I : Type) where
  w : I → ℕ
  leitet : Finset I

structure Eingang (I : Type) where
  muster : Finset I
  kopie : Bool
  lernen : Bool

variable {I : Type} [DecidableEq I]

def antrieb (s : Zustand I) (x : Eingang I) : ℤ :=
  (x.muster.card : ℤ) - 16 * ((x.muster ∆ s.leitet).card : ℤ) -
    (if x.kopie then 128 else 0)

def gewicht (s : Zustand I) (X : Finset I) (i : I) :=
  if i ∈ X then min 4 (s.w i + 1) else s.w i - 1

def leereKopie (x : Eingang I) : Bool :=
  x.kopie && x.lernen && decide (x.muster = ∅)

variable [Fintype I]

/-- Vorläufige Leitung wie in CheckLiveProvisional.lean. Die Bestätigung
wird an allen alten Gewichten der eigenen Zelle geprüft. -/
def h203 (s : Zustand I) (x : Eingang I) : Zustand I :=
  if x.kopie = true ∧ x.lernen = true then
    let w := gewicht s x.muster
    ⟨w, univ.filter fun i => 2 ≤ w i ∨ (1 ≤ w i ∧
      ((¬ ∃ j, 2 ≤ s.w j) ∨ i ∈ s.leitet))⟩
  else s

def h210 (s : Zustand I) (x : Eingang I) : Zustand I :=
  if leereKopie x then s else h203 s x

theorem passiv (s : Zustand I) (x : Eingang I) (h : x.kopie = false ∨ x.lernen = false) :
    h210 s x = s := by
  rcases h with h | h <;> simp [h210, h203, h]

theorem leer (s : Zustand I) (x : Eingang I) (h : x.muster = ∅) :
    h210 s x = s := by
  cases hk : x.kopie <;> cases hl : x.lernen <;> simp [leereKopie, h210, h203, h, hk, hl]

theorem nichtleer (s : Zustand I) (x : Eingang I) (h : x.muster.Nonempty) :
    h210 s x = h203 s x := by
  simp [h210, leereKopie, h.ne_empty]

/-- Beide Varianten lesen vor der Plastizität. -/
def fenster (f : Zustand I → Eingang I → Zustand I) (s : Zustand I) (x : Eingang I) :=
  (antrieb s x, f s x)

theorem auslesen (s : Zustand I) (x : Eingang I) :
    (fenster h210 s x).1 = (fenster h203 s x).1 := rfl

theorem leere_wirkung (s : Zustand I) (x : Eingang I)
    (hx : x.muster = ∅) (hk : x.kopie = true) :
    (fenster h210 s x).2.w = s.w ∧ (fenster h210 s x).2.leitet = s.leitet ∧
    (fenster h210 s x).1 = -16 * (s.leitet.card : ℤ) - 128 ∧
    (fenster h210 s x).1 < 8 := by
  simp [fenster, leer s x hx, antrieb, hx, hk, Finset.symmDiff_def]
  omega

/-- Die Folge darf beliebig zwischen echten Änderungen, leeren
Rückmeldungen, fremden Tasten und gesperrtem Lernen wechseln. -/
theorem entfernen (s : Zustand I) (xs : List (Eingang I)) :
    xs.foldl h210 s = (xs.filter fun x => !leereKopie x).foldl h203 s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : leereKopie x <;> simp [h210, h, ih]

theorem ohne_leere_kopien (s : Zustand I) (xs : List (Eingang I))
    (h : ∀ x ∈ xs, x.kopie = true → x.lernen = true → x.muster.Nonempty) :
    xs.foldl h210 s = xs.foldl h203 s := by
  have behalten : xs.filter (fun x => !leereKopie x) = xs := by
    apply List.filter_eq_self.mpr
    intro x hx
    by_cases hk : x.kopie = true
    · by_cases hl : x.lernen = true
      · simp [leereKopie, (h x hx hk hl).ne_empty]
      · simp [leereKopie, hl]
    · simp [leereKopie, hk]
  rw [entfernen, behalten]

/-- Auch beim erneuten Ausführen der gefilterten Folge mit H210
ist der gesamte Kontaktzustand einschließlich der Schalter gleich. -/
theorem kuerzen (s : Zustand I) (xs : List (Eingang I)) :
    xs.foldl h210 s = (xs.filter fun x => !leereKopie x).foldl h210 s := by
  rw [entfernen]
  symm
  apply ohne_leere_kopien
  intro x hx hk hl
  have behalten := (List.mem_filter.mp hx).2
  by_contra h
  have leer₀ := Finset.not_nonempty_iff_eq_empty.mp h
  simp [leereKopie, hk, hl, leer₀] at behalten

theorem nur_leere_wirkungen (s : Zustand I) (xs : List (Eingang I))
    (h : ∀ x ∈ xs, x.kopie = true → x.lernen = true → x.muster = ∅) :
    xs.foldl h210 s = s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have hs : h210 s x = s := by
      by_cases hk : x.kopie = true
      · by_cases hl : x.lernen = true
        · exact leer _ _ (h x (by simp) hk hl)
        · exact passiv _ _ (Or.inr (by simpa using hl))
      · exact passiv _ _ (Or.inl (by simpa using hk))
    rw [List.foldl_cons, hs]
    exact ih s (fun y hy => h y (List.mem_cons_of_mem _ hy))

section Grenze

/-- Wiederholte Wirkung einer eigenen Taste bei freigegebenem Lernen. -/
def wieder (s : Zustand I) (X : Finset I) : ℕ → Zustand I
  | 0 => s
  | n+1 => h210 (wieder s X n) ⟨X,true,true⟩

private theorem zaehler (s : Zustand I) (hs : ∀ i, s.w i ≤ 4) (X : Finset I)
    (hx : X.Nonempty) (n : ℕ) (i : I) :
    (wieder s X n).w i = if i ∈ X then min 4 (s.w i + n) else s.w i - n := by
  induction n with
  | zero => simp [wieder, min_eq_right (hs i)]
  | succ n ih =>
    rw [wieder, nichtleer _ _ hx]
    change gewicht (wieder s X n) X i = _
    rw [gewicht, ih]
    split <;> omega

/-- Die Grenze aus CheckContactSpoof.lean bleibt für jede nichtleere
falsche Rückmeldung X bestehen. Nach vier Kopien sind alle fremden
Kontakte stumm, unabhängig vom vorherigen Schaltzustand. -/
theorem verdraengung (s : Zustand I) (hs : ∀ i, s.w i ≤ 4) (X : Finset I)
    (hx : X.Nonempty) :
    (wieder s X 4).leitet = X ∧
      ∀ i, (wieder s X 4).w i = if i ∈ X then 4 else 0 := by
  have hw (i : I) : (wieder s X 4).w i = if i ∈ X then 4 else 0 := by
    have := hs i
    rw [zaehler s hs X hx]
    split <;> omega
  refine ⟨?_, hw⟩
  ext i
  have hi : gewicht (wieder s X 3) X i = if i ∈ X then 4 else 0 := by
    have e := hw i
    rw [wieder, nichtleer _ _ hx] at e
    exact e
  rw [wieder, nichtleer _ _ hx]
  by_cases h : i ∈ X <;> simp [h203, hi, h]

/-- Bei disjunkten Mustern mit jeweils mindestens acht Merkmalen
wechselt sogar der eindeutige lokale Schwellenerfolg von Y zu X.
Diese zwei Ausleseproben sind jeweils ohne eigene Kopie. -/
theorem wechsel (s : Zustand I) (hs : ∀ i, s.w i ≤ 4) (X Y : Finset I)
    (hx : 8 ≤ X.card) (hy : 8 ≤ Y.card) (h : Disjoint X Y) (alt : s.leitet = Y) :
    let neu := wieder s X 4
    8 ≤ antrieb s ⟨Y,false,false⟩ ∧ antrieb s ⟨X,false,false⟩ < 8 ∧
      antrieb neu ⟨Y,false,false⟩ < 8 ∧ 8 ≤ antrieb neu ⟨X,false,false⟩ := by
  have eq := (verdraengung s hs X (Finset.card_pos.mp (by omega))).1
  have xy : X ∆ Y = X ∪ Y := by
    rw [Finset.symmDiff_def, sdiff_eq_self_of_disjoint h, sdiff_eq_self_of_disjoint h.symm]
  simp [antrieb, eq, alt, symmDiff_comm Y X, xy, card_union_of_disjoint h]
  omega

end Grenze
end Research.EvidenceGate
