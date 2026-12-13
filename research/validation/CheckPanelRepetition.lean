import Mathlib

/-!
H179. Eine Ausgangsfolge und k exakte Kopien desselben Blocks.
Ein Paar enthält den tatsächlich verwendeten Bildeingang x und die
örtliche Erregung z. Auch das erste Paar jeder Kopie muss feststehen.
Ein anderer Bildübergang kann diese Annahme verletzen.

Wir rechnen mit ganzen Zahlen und einem festen Ablesebild q. Die
virtuelle Fortsetzung erweitert keine reale Speichergrenze und liefert
keine Aussage über die Tastenwahl oder sichtbare Antworten im Gast.
-/
namespace Research.PanelRepetition
open Finset

abbrev Bild (J : Type) := J → ℤ
abbrev Folge (J : Type) := List (Bild J × ℤ)

variable {J : Type} (vor block : Folge J)

def kurs : ℕ → Folge J
  | 0 => vor
  | k+1 => kurs k ++ block

def summe (xs : Folge J) (f : Bild J × ℤ → ℤ) := (xs.map f).sum
def n (xs : Folge J) : ℤ := xs.length
def X (xs : Folge J) (j : J) := summe xs (fun p => p.1 j)
def Z (xs : Folge J) := summe xs Prod.snd
def P (xs : Folge J) (j : J) := summe xs (fun p => p.1 j * p.2)
def C (xs : Folge J) (j : J) := n xs * P xs j - X xs j * Z xs
def Y (xs : Folge J) (q : Bild J) (j : J) := n xs * q j - X xs j

theorem anzahl (k : ℕ) :
    n (kurs vor block k) = n vor + k * n block := by
  induction k with
  | zero => simp [kurs]
  | succ k ih =>
    unfold n at *
    simp only [kurs, List.length_append, Nat.cast_add, Nat.cast_succ, ih]
    ring

theorem summen (k : ℕ) (f : Bild J × ℤ → ℤ) :
    summe (kurs vor block k) f = summe vor f + k * summe block f := by
  induction k with
  | zero => simp [kurs]
  | succ k ih =>
    unfold summe at *
    simp only [kurs, List.map_append, List.sum_append, Nat.cast_succ, ih]
    ring

/-- Der lineare Koeffizient enthält beide gemischten Produkte. -/
def M (j : J) := n vor * P block j + n block * P vor j -
    X vor j * Z block - X block j * Z vor

theorem quadratisch (k : ℕ) (j : J) :
    C (kurs vor block k) j = C block j * k^2 + M vor block j * k + C vor j := by
  simp only [C, M, X, Z, P, anzahl, summen]
  ring

theorem affin (q : Bild J) (k : ℕ) (j : J) :
    Y (kurs vor block k) q j = Y vor q j + k * Y block q j := by
  simp only [Y, X, anzahl, summen]
  ring

theorem fortsetzung (k t : ℕ) :
    kurs vor block (k+t) = kurs (kurs vor block k) block t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, kurs, ih]
                 rfl

variable [Fintype J] (q : Bild J)

def D (xs : Folge J) (q : Bild J) : ℤ := ∑ j, C xs j * Int.sign (Y xs q j)

def A := ∑ j, C block j * Int.sign (Y vor q j)
def B := ∑ j, M vor block j * Int.sign (Y vor q j)

/-- Bei unverändertem Vorzeichen an jedem Kontakt genügen drei
Koeffizienten. Ein durchgehend verschwindendes Y trägt null bei. -/
theorem strom (k : ℕ)
    (h : ∀ j, Int.sign (Y (kurs vor block k) q j) = Int.sign (Y vor q j)) :
    D (kurs vor block k) q = A vor block q * k^2 + B vor block q * k + D vor q := by
  simp only [D, A, B, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [h, quadratisch]
  ring

private theorem monoton : Monotone Int.sign := by
  intro x y h
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [Int.sign_eq_neg_one_of_neg hx]
    rcases Int.sign_trichotomy y with hy | hy | hy <;> omega
  · rw [hx, Int.sign_zero, Int.sign_nonneg_iff]
    omega
  · rw [Int.sign_eq_one_of_pos hx, Int.sign_eq_one_of_pos (hx.trans_le h)]

/-- Für ein endliches Intervall genügt der Vergleich beider Enden.
Die Variable t zählt ab dem linken Ende k₀. -/
theorem intervall (k₀ m : ℕ)
    (h : ∀ j, Int.sign (Y (kurs vor block (k₀+m)) q j) =
              Int.sign (Y (kurs vor block k₀) q j)) (t : ℕ) (ht : t ≤ m) :
    let start := kurs vor block k₀
    D (kurs vor block (k₀+t)) q = A start block q * t^2 + B start block q * t + D start q := by
  dsimp only
  rw [fortsetzung]
  apply strom
  intro j
  specialize h j
  rw [fortsetzung, affin] at h
  rw [affin]
  have tm : (t : ℤ) ≤ m := by exact_mod_cast ht
  rcases le_total 0 (Y block q j) with hz | hz
  · exact le_antisymm ((monoton (add_le_add_right (mul_le_mul_of_nonneg_right tm hz) _)).trans h.le)
      (monoton (le_add_of_nonneg_right (mul_nonneg (by positivity) hz)))
  · exact le_antisymm (monoton (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)))
      (h.ge.trans (monoton (add_le_add_right (mul_le_mul_of_nonpos_right tm hz) _)))

/-- Nullsteigung erlaubt auch ein permanentes Y = 0. Bei positiver
oder negativer Steigung muss das entsprechende Vorzeichen strikt sein. -/
def stabil (k₀ : ℕ) : Prop :=
  ∀ j, Y block q j = 0 ∨
    (0 < Y (kurs vor block k₀) q j ∧ 0 < Y block q j) ∨
    (Y (kurs vor block k₀) q j < 0 ∧ Y block q j < 0)

/-- Eine grobe endliche Schranke genügt für alle Kontakte zugleich.
Jede von null verschiedene ganzzahlige Steigung hat Betrag mindestens eins. -/
theorem endliche_schranke (k₀ : ℕ)
    (gross : (∑ j, (Y vor q j).natAbs) < k₀) : stabil vor block q k₀ := by
  intro j
  have hj : (Y vor q j).natAbs ≤ ∑ i, (Y vor q i).natAbs :=
    single_le_sum (f := fun i => (Y vor q i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have schranke := lt_of_le_of_lt hj gross
  rw [affin]
  rcases lt_trichotomy (Y block q j) 0 with hz | hz | hz
  · right
    right
    have h := mul_le_mul_of_nonneg_left (show Y block q j ≤ -1 by omega) (Int.natCast_nonneg k₀)
    rw [mul_neg_one] at h
    exact ⟨by omega, hz⟩
  · exact Or.inl hz
  · right
    left
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ Y block q j by omega) (Int.natCast_nonneg k₀)
    rw [mul_one] at h
    exact ⟨by omega, hz⟩

omit [Fintype J] in
theorem vorzeichen (k₀ : ℕ) (h : stabil vor block q k₀) (t : ℕ) (j : J) :
    Int.sign (Y (kurs vor block (k₀+t)) q j) = Int.sign (Y (kurs vor block k₀) q j) := by
  rw [fortsetzung, affin]
  rcases h j with hz | ⟨hy,hz⟩ | ⟨hy,hz⟩
  · simp [hz]
  · have hp := add_pos_of_pos_of_nonneg hy (mul_nonneg (Int.natCast_nonneg t) hz.le)
    rw [Int.sign_eq_one_of_pos hp, Int.sign_eq_one_of_pos hy]
  · have hn := add_neg_of_neg_of_nonpos hy (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg t) hz.le)
    rw [Int.sign_eq_neg_one_of_neg hn, Int.sign_eq_neg_one_of_neg hy]

theorem ab_start (k₀ : ℕ) (h : stabil vor block q k₀) (t : ℕ) :
    let start := kurs vor block k₀
    D (kurs vor block (k₀+t)) q = A start block q * t^2 + B start block q * t + D start q :=
  intervall vor block q k₀ t (vorzeichen vor block q k₀ h t) t le_rfl

/-- Auch bei D = 0 wählt der lokale Vergleich den langsamen Zerfall. -/
theorem langsam (k₀ : ℕ) (h : stabil vor block q k₀)
    (ha : 0 ≤ A (kurs vor block k₀) block q) (hb : 0 ≤ B (kurs vor block k₀) block q)
    (hc : 0 ≤ D (kurs vor block k₀) q) (t : ℕ) :
    0 ≤ D (kurs vor block (k₀+t)) q := by
  rw [ab_start vor block q k₀ h t]
  positivity

theorem schnell (k₀ : ℕ) (h : stabil vor block q k₀)
    (ha : A (kurs vor block k₀) block q ≤ 0) (hb : B (kurs vor block k₀) block q ≤ 0)
    (hc : D (kurs vor block k₀) q < 0) (t : ℕ) :
    D (kurs vor block (k₀+t)) q < 0 := by
  rw [ab_start vor block q k₀ h t]
  exact add_neg_of_nonpos_of_neg (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))
    (mul_nonpos_of_nonpos_of_nonneg hb (Int.natCast_nonneg t))) hc

end Research.PanelRepetition
