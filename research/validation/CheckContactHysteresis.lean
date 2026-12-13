import Mathlib

/-!
H200. Kontrollvariante zur lokalen Regel aus H195. Die Kopie der
eigenen Taste und das Bildmuster bestimmen das Gewicht. Ein weiteres
Bit hält bei Gewicht eins den bisherigen Leitungszustand fest. Es
gibt keine Eingabe über erwünschte oder fehlerhafte Zuordnungen.
Die Aussagen betreffen Kontakte bei identischen Beobachtungen,
ohne Annahmen über folgende Bilder oder die Tastenwahl.
-/
namespace Research.ContactHysteresis
open Finset

structure Reiz where
  kopie : Bool
  muster : Bool
  deriving DecidableEq

structure Zustand where
  w : ℕ
  leitet : Bool
  deriving DecidableEq

def start : Zustand := ⟨0, false⟩
def ja : Reiz := ⟨true, true⟩
def nein : Reiz := ⟨true, false⟩

def basis (w : ℕ) (x : Reiz) :=
  if x.kopie then (if x.muster then min 4 (w+1) else w-1) else w

def schritt (s : Zustand) (x : Reiz) : Zustand :=
  if x.kopie then
    let w := basis s.w x
    ⟨w, decide (2 ≤ w ∨ (s.leitet = true ∧ 1 ≤ w))⟩
  else s

def gueltig (s : Zustand) :=
  s.w ≤ 4 ∧ (s.leitet = true → 1 ≤ s.w) ∧ (2 ≤ s.w → s.leitet = true)

theorem passiv (s : Zustand) (m : Bool) : schritt s ⟨false, m⟩ = s := rfl

/-- Auch zwischen zwei Bestätigungen dürfen beliebig viele Fenster
ohne zugehörige Kopie entfallen, unabhängig von deren Mustern. -/
theorem auslassen (xs : List Reiz) (s : Zustand) :
    (xs.filter Reiz.kopie).foldl schritt s = xs.foldl schritt s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k, m⟩
    cases k <;> simp [passiv, ih]

theorem gewicht (s : Zustand) (x : Reiz) : (schritt s x).w = basis s.w x := by
  rcases x with ⟨k, m⟩
  cases k <;> rfl

theorem erhaltung (s : Zustand) (hs : gueltig s) (x : Reiz) :
    gueltig (schritt s x) := by
  rcases x with ⟨k, m⟩
  cases k with
  | false => exact hs
  | true =>
    have h := hs.1
    cases m <;> simp [gueltig, schritt, basis] <;> omega

theorem folge (xs : List Reiz) (s : Zustand) (hs : gueltig s) :
    gueltig (xs.foldl schritt s) ∧ (xs.foldl schritt s).w = xs.foldl basis s.w := by
  induction xs generalizing s with
  | nil => exact ⟨hs, rfl⟩
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ← gewicht]
    exact ih _ (erhaltung s hs x)

/-- Alle leitenden Kontakte leiten auch in der Basis. Nur bei
Gewicht eins können sich die beiden Leitungszustände unterscheiden. -/
theorem vergleich (xs : List Reiz) :
    let s := xs.foldl schritt start
    let w := xs.foldl basis 0
    s.w = w ∧ (s.leitet = true → 1 ≤ w) ∧ (2 ≤ w → s.leitet = true) ∧
      (1 ≤ w → s.leitet = false → w = 1) := by
  obtain ⟨⟨_, ha, hb⟩, hw⟩ := folge xs start (by simp [gueltig, start])
  change (xs.foldl schritt start).w = xs.foldl basis 0 at hw
  rw [hw] at ha hb
  refine ⟨hw, ha, hb, fun h₁ h₂ => ?_⟩
  have : ¬ 2 ≤ xs.foldl basis 0 := fun h => Bool.noConfusion (h₂.symm.trans (hb h))
  omega

/-- Zwei Treffer und ein fehlendes Muster in anderer Reihenfolge
führen bei Gewicht eins zu verschiedener Leitung. Der erste Verlauf
erreicht zuvor Gewicht zwei. -/
theorem geschichte :
    [ja, ja, nein].foldl schritt start = ⟨1, true⟩ ∧
    [ja, nein, ja].foldl schritt start = ⟨1, false⟩ := by
  decide

theorem loeschung (s : Zustand) (hs : gueltig s) :
    (List.replicate 4 nein).foldl schritt s = start := by
  obtain ⟨⟨_, ha, _⟩, hw⟩ := folge (List.replicate 4 nein) s hs
  have h := hs.1
  have null : (List.replicate 4 nein).foldl basis s.w = 0 := by
    change s.w - 1 - 1 - 1 - 1 = 0
    omega
  rw [null] at hw
  rw [hw] at ha
  generalize (List.replicate 4 nein).foldl schritt s = t at ha hw ⊢
  rcases t with ⟨w, b⟩
  cases b <;> simp_all [start]

theorem vier_noetig :
    (List.replicate 3 nein).foldl schritt ⟨4, true⟩ = ⟨1, true⟩ := by
  decide

section Muster

variable {I : Type} [DecidableEq I]

/-- Jeder Eintrag ist ein Bild mit einer Rückmeldung für dieselbe
Bahn. Ein Kontakt liest nur die Zugehörigkeit seines Musters. -/
def lesen (i : I) (s : Zustand) (X : Finset I) := schritt s ⟨true, decide (i ∈ X)⟩
def leitung [Fintype I] (xs : List (Finset I)) :=
  univ.filter fun i => (xs.foldl (lesen i) start).leitet

theorem wechsel [Fintype I] (A B : Finset I) :
    leitung [A] = ∅ ∧ leitung [A, B] = A ∩ B ∧
    leitung [A, A, B] = A ∧ leitung [A, A, B, B] = B := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> rw [leitung, mem_filter] <;>
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [lesen, ha, hb] <;> decide

/-- Nach A oder A A stellt die Folge B A den jeweiligen Zustand
exakt wieder her, sofern sich die Mustermengen nicht überschneiden. -/
private theorem paar (A B : Finset I) (hd : Disjoint A B) (i : I)
    (P : List (Finset I)) (hp : P = [A] ∨ P = [A, A]) :
    (P ++ [B, A]).foldl (lesen i) start = P.foldl (lesen i) start := by
  have h : i ∈ A → i ∉ B := fun hi => disjoint_left.mp hd hi
  rcases hp with rfl | rfl <;>
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [lesen, ha, hb] at h ⊢ <;> decide

def paare (B A : Finset I) (n : ℕ) := (List.replicate n [B, A]).flatten

theorem periodisch [Fintype I] (A B : Finset I) (hd : Disjoint A B)
    (P Q : List (Finset I)) (hp : P = [A] ∨ P = [A, A]) (n : ℕ) :
    leitung (P ++ paare B A n ++ Q) = leitung (P ++ Q) := by
  have gleich (i : I) :
      (P ++ paare B A n).foldl (lesen i) start = P.foldl (lesen i) start := by
    induction n with
    | zero => simp [paare]
    | succ n ih =>
      have h : paare B A (n+1) = [B, A] ++ paare B A n := by
        rw [paare, List.replicate_succ, List.flatten_cons]
        rfl
      rw [h, ← List.append_assoc, List.foldl_append, paar A B hd i P hp]
      rwa [List.foldl_append] at ih
  ext i
  rw [leitung, leitung, mem_filter, mem_filter, List.foldl_append, gleich,
    List.foldl_append]

/-- Strenge Abwechslung ab leerem Start lässt alle Kontakte stumm.
Eine zweite anfängliche Bestätigung von A genügt, damit genau A
über beliebig viele folgende Wechsel hinweg leitet. Das gilt nach
beiden Hälften jedes Paars, auch wenn A eine Fehlzuordnung war. -/
theorem reihenfolge [Fintype I] (A B : Finset I) (hd : Disjoint A B) (n : ℕ) :
    leitung ([A] ++ paare B A n) = ∅ ∧
    leitung ([A] ++ paare B A n ++ [B]) = ∅ ∧
    leitung ([A, A] ++ paare B A n) = A ∧
    leitung ([A, A] ++ paare B A n ++ [B]) = A := by
  have kurz := periodisch A B hd [A] (hp := Or.inl rfl) (n := n)
  have lang := periodisch A B hd [A, A] (hp := Or.inr rfl) (n := n)
  have h₁ := kurz []
  have h₂ := lang []
  simp only [List.append_nil] at h₁ h₂
  rw [h₁, kurz [B], h₂, lang [B]]
  obtain ⟨eins, zwei, drei, _⟩ := wechsel A B
  have aa := (wechsel A A).2.1
  rw [inter_self] at aa
  exact ⟨eins, zwei.trans (disjoint_iff_inter_eq_empty.mp hd), aa, drei⟩

end Muster
end Research.ContactHysteresis
