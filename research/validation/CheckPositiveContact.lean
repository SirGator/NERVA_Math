import Mathlib

/-!
H195. Die lokale Regel erhält nur die Kopie der eigenen Taste und die
Anwesenheit eines Bildmusters. Eine Spur verstärkt einen erneuten
gemeinsamen Treffer. Verglichen werden identische Eingabefolgen.
Das Gegenbeispiel betrifft die lokale Feuerschwelle einer einzelnen
Bahn. Es trifft keine Aussage über spätere Tasten oder die VM.
-/
namespace Research.PositiveContact
open Finset
open scoped symmDiff

structure Reiz where
  kopie : Bool
  muster : Bool
  deriving DecidableEq

structure Zustand where
  w : ℕ
  e : ℕ
  deriving DecidableEq

def start : Zustand := ⟨0,0⟩
def gueltig (s : Zustand) := s.w ≤ 4 ∧ s.e ≤ 2
def treffer (x : Reiz) := x.kopie && x.muster

def basis (w : ℕ) (x : Reiz) :=
  if x.kopie then (if x.muster then min 4 (w+1) else w-1) else w

/-- Die Verstärkung liest die alte Spur. Subtraktion in ℕ endet bei null. -/
def schritt (s : Zustand) (x : Reiz) : Zustand :=
  if treffer x then ⟨min 4 (s.w + 1 + (if 0 < s.e then 1 else 0)), 2⟩
  else ⟨if x.kopie then s.w-1 else s.w, s.e-1⟩

theorem ohne_kopie (s : Zustand) (m : Bool) :
    schritt s ⟨false,m⟩ = ⟨s.w, s.e-1⟩ := rfl

/-- Ab Gewicht drei erreicht schon die Basis beim Treffer die
Sättigung. Nur unterhalb davon wächst das Gewicht zusätzlich. -/
theorem selektiv (s : Zustand) (x : Reiz) :
    (schritt s x).w = basis s.w x +
      (if treffer x = true ∧ 0 < s.e ∧ s.w < 3 then 1 else 0) := by
  rcases x with ⟨k, m⟩
  cases k <;> cases m <;> simp [schritt, basis, treffer]
  split_ifs <;> omega

theorem spur (s : Zustand) (x : Reiz) :
    (schritt s x).e = if treffer x then 2 else s.e-1 := by
  unfold schritt
  split <;> rfl

theorem erster (x : Reiz) : (schritt start x).w = basis 0 x := by
  simp [selektiv, start]

/-- Jedes Fenster zählt, auch wenn keine Kopie eintrifft. Die letzte
gemeinsame Aktivität vor einem oder zwei Schritten genügt. -/
theorem zeitfenster (s : Zustand) (hs : gueltig s) (x y : Reiz) :
    0 < (schritt (schritt s x) y).e ↔ treffer x = true ∨ treffer y = true := by
  have he := hs.2
  rw [spur, spur]
  cases treffer x <;> cases treffer y <;> simp
  omega

theorem erhaltung (s : Zustand) (hs : gueltig s) (x : Reiz) :
    gueltig (schritt s x) := by
  unfold gueltig at hs ⊢
  unfold schritt
  split_ifs <;> dsimp only <;> omega

theorem dominanz (b : ℕ) (s : Zustand) (h : b ≤ s.w) (x : Reiz) :
    basis b x ≤ (schritt s x).w := by
  rw [selektiv]
  apply le_trans _ (Nat.le_add_right _ _)
  unfold basis
  split_ifs <;> omega

/-- Die Länge der Folge ist beliebig. Insbesondere kann bei gleicher
Leitungsschwelle kein in der Basis leitender Kontakt verloren gehen. -/
theorem folge (xs : List Reiz) (s : Zustand) (b : ℕ) (hs : gueltig s) (h : b ≤ s.w) :
    gueltig (xs.foldl schritt s) ∧ xs.foldl basis b ≤ (xs.foldl schritt s).w := by
  induction xs generalizing s b with
  | nil => exact ⟨hs, h⟩
  | cons x xs ih => exact ih _ _ (erhaltung s hs x) (dominanz b s h x)

def ja : Reiz := ⟨true,true⟩
def nein : Reiz := ⟨true,false⟩

/-- Eine einzelne erneute Bestätigung erklärt den Unterschied nach
zwei Gegenbeispielen. Die dritte unpassende Kopie entfernt ihn. -/
theorem korrektur :
    let xs := [ja,ja,nein,nein]
    [ja,ja].foldl schritt start = ⟨3,2⟩ ∧ [ja,ja].foldl basis 0 = 2 ∧
      xs.foldl schritt start = ⟨1,0⟩ ∧ xs.foldl basis 0 = 0 ∧
      (xs ++ [nein]).foldl schritt start = start := by
  decide

theorem abbau (n : ℕ) (s : Zustand) :
    (List.replicate n nein).foldl schritt s = ⟨s.w-n, s.e-n⟩ := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    change Zustand.mk (s.w-1-n) (s.e-1-n) = _
    rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm 1 n]

theorem vier (s : Zustand) (hs : gueltig s) :
    (List.replicate 4 nein).foldl schritt s = start := by
  rw [abbau, Nat.sub_eq_zero_of_le hs.1, Nat.sub_eq_zero_of_le (hs.2.trans (by decide : 2 ≤ 4))]
  rfl

section Erkennung

variable {I : Type} [DecidableEq I]

def antrieb (C X : Finset I) : ℤ := (X.card : ℤ) - 16 * ((C ∆ X).card : ℤ)

/-- Zwei Rückmeldungen zu U mit p Schritten ohne Kopie dazwischen.
Danach folgen n Rückmeldungen zu X auf derselben Bahn. U und X
dürfen sich beliebig überschneiden. -/
def beobachtungen (U X : Finset I) (p n : ℕ) (i : I) : List Reiz :=
  let alt : Reiz := ⟨true,decide (i ∈ U)⟩
  let neu : Reiz := ⟨true,decide (i ∈ X)⟩
  [alt] ++ List.replicate p ⟨false,false⟩ ++ [alt] ++ List.replicate n neu

def grund (U X : Finset I) (p n : ℕ) :=
  (U ∪ X).filter fun i => 0 < (beobachtungen U X p n i).foldl basis 0
def positiv (U X : Finset I) (p n : ℕ) :=
  (U ∪ X).filter fun i => 0 < ((beobachtungen U X p n i).foldl schritt start).w

/-- Nach zwei neuen Rückmeldungen leiten nur bei noch wirksamer
früherer Spur auch die alten Kontakte außerhalb von X. Eine dritte
Rückmeldung zu X beseitigt diesen Unterschied. -/
theorem leitend (U X : Finset I) :
    grund U X 0 2 = X ∧ positiv U X 0 2 = U ∪ X ∧
      positiv U X 0 3 = X ∧ positiv U X 2 2 = X ∧ grund U X 2 2 = X := by
  unfold grund positiv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> rw [mem_filter] <;>
    by_cases hu : i ∈ U <;> by_cases hx : i ∈ X <;>
    simp [beobachtungen, hu, hx] <;> decide

/-- Jeder zusätzliche Kontakt außerhalb von X kostet 16 Einheiten.
Vier davon reichen bei 64 aktiven Mustern, um die lokale Antwort
unter die Feuerschwelle acht zu drücken. -/
theorem gegenbeispiel :
    let U := range 68
    let X := range 64
    antrieb (grund U X 0 2) X = 64 ∧ antrieb (positiv U X 0 2) X = 0 ∧
      8 ≤ antrieb (grund U X 0 2) X ∧ antrieb (positiv U X 0 2) X < 8 := by
  have h : range 64 ⊆ range 68 := range_mono (by decide)
  obtain ⟨a, b, _⟩ := leitend (range 68) (range 64)
  rw [union_eq_left.mpr h] at b
  have hd : (range 68 ∆ range 64).card = 4 := by
    rw [Finset.symmDiff_def, sdiff_eq_empty_iff_subset.mpr h, union_empty,
      card_sdiff_of_subset h, card_range, card_range]
  norm_num [a, b, antrieb, hd]

end Erkennung
end Research.PositiveContact
