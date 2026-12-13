import Mathlib

/-!
H181. Rationale Eckwerte eines Bereichs normalisierter Häufigkeiten.
Jeder Kontakt j einer Zelle verwendet dieselben nichtnegativen Gewichte
für n, X, Z und P. Die Summe der Gewichte ist eins. Für ein festes Bild q
ist damit auch Y affin. Die Zuordnung der realen Häufigkeiten zu diesen
Bereichen und die Prüfung der Eckwerte sind gesonderte Aufgaben.

Die Schranke gilt für den lokalen Strom. Sie setzt weder eine bestimmte
Blocklänge noch eine Ausführung der fortgesetzten Kurse im Gast voraus.
-/
namespace Research.PanelCone
open Finset

structure Zustand (J : Type) where
  n : ℚ
  X : J → ℚ
  Z : ℚ
  P : J → ℚ

variable {I J : Type}

def C (s : Zustand J) (j : J) := s.n * s.P j - s.X j * s.Z
def Y (s : Zustand J) (q : J → ℚ) (j : J) := s.n * q j - s.X j
def sgn (y : ℚ) : ℚ := if 0 < y then 1 else if y < 0 then -1 else 0
def D [Fintype J] (s : Zustand J) (q : J → ℚ) := ∑ j, C s j * sgn (Y s q j)

def skaliert (t : ℚ) (s : Zustand J) : Zustand J :=
  ⟨t*s.n, fun j => t*s.X j, t*s.Z, fun j => t*s.P j⟩

theorem skalierung [Fintype J] (s : Zustand J) (q : J → ℚ) (t : ℚ) (ht : 0 < t) :
    D (skaliert t s) q = t^2 * D s q := by
  simp only [D, mul_sum]
  apply sum_congr rfl
  intro j _
  have hy : Y (skaliert t s) q j = t * Y s q j := by
    simp only [Y, skaliert]
    ring
  rw [hy]
  have neg (y : ℚ) : t * y < 0 ↔ y < 0 := by
    simpa using (mul_lt_mul_iff_right₀ ht : t * y < t * 0 ↔ y < 0)
  simp only [sgn, mul_pos_iff_of_pos_left ht, neg, C, skaliert]
  ring

variable [Fintype I] (w : I → ℚ) (e : I → Zustand J) (q : J → ℚ)

def mittel (x : I → ℚ) := ∑ i, w i * x i
def doppelt (f : I → I → ℚ) := mittel w (fun i => mittel w (f i))

def mischung : Zustand J :=
  ⟨mittel w (fun i => (e i).n), fun j => mittel w (fun i => (e i).X j),
   mittel w (fun i => (e i).Z), fun j => mittel w (fun i => (e i).P j)⟩

theorem affin (j : J) :
    Y (mischung w e) q j = mittel w (fun i => Y (e i) q j) := by
  simp only [Y, mischung, mittel, sum_mul, ← sum_sub_distrib, mul_sub, mul_assoc]

def paar (j : J) (i k : I) := (e i).n * (e k).P j - (e i).X j * (e k).Z

theorem zerlegung (j : J) :
    C (mischung w e) j = doppelt w (paar e j) := by
  simp only [C, mischung, doppelt, mittel, paar]
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro k _
  ring

/-- Der ungeteilte Kreuzterm ist auch für gleiche Ecken definiert. -/
def kreuz (j : J) (i k : I) :=
  (e i).n * (e k).P j + (e k).n * (e i).P j -
    (e i).X j * (e k).Z - (e k).X j * (e i).Z

def symmPaar (j : J) (i k : I) := kreuz e j i k / 2

theorem symmetrisch (j : J) :
    C (mischung w e) j = doppelt w (symmPaar e j) := by
  rw [zerlegung]
  have tausch : doppelt w (fun i k => paar e j k i) = doppelt w (paar e j) := by
    simp only [doppelt, mittel, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    ring
  have h : doppelt w (symmPaar e j) =
      (doppelt w (paar e j) + doppelt w (fun i k => paar e j k i)) / 2 := by
    simp only [doppelt, mittel, symmPaar, kreuz, paar, mul_sum, ← sum_add_distrib, sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring
  rw [h, tausch]
  ring

variable (hw : ∀ i, 0 ≤ w i) (eins : ∑ i, w i = 1)
include hw eins

private theorem positiv {x : I → ℚ} (h : ∀ i, 0 < x i) : 0 < mittel w x := by
  have ex : ∃ i, 0 < w i := by
    by_contra! h'
    have hsum : ∑ i, w i ≤ 0 := sum_nonpos (fun i _ => h' i)
    linarith
  obtain ⟨i,hi⟩ := ex
  exact sum_pos' (fun k _ => mul_nonneg (hw k) (h k).le)
    ⟨i, mem_univ i, mul_pos hi (h i)⟩

private theorem negativ {x : I → ℚ} (h : ∀ i, x i < 0) : mittel w x < 0 := by
  have hp := positiv w hw eins (x := fun i => -x i) (fun i => neg_pos.mpr (h i))
  simpa only [mittel, mul_neg, sum_neg_distrib, neg_pos] using hp

/-- Ein einzelner Nullwert neben positiven oder negativen Werten zählt
als unsicher. Nur durchgehend verschwindende Eingänge tragen sicher null bei. -/
def schranke (y : I → ℚ) (c : ℚ) : ℚ :=
  if ∀ i, 0 < y i then c
  else if ∀ i, y i < 0 then -c
  else if ∀ i, y i = 0 then 0
  else |c|

theorem kontakt (y : I → ℚ) (c : ℚ) :
    c * sgn (mittel w y) ≤ schranke y c := by
  unfold schranke
  split
  · next h => simp [sgn, positiv w hw eins h]
  split
  · next h =>
      have hn := negativ w hw eins h
      simp [sgn, hn, hn.not_gt]
  split
  · next h => simp [sgn, mittel, h]
  · unfold sgn
    split
    · simpa only [mul_one] using le_abs_self c
    split
    · simpa only [mul_neg_one] using neg_le_abs c
    · simpa only [mul_zero] using abs_nonneg c

omit hw eins in
private theorem kontakte [Fintype J] (f : J → I → ℚ) :
    (∑ j, mittel w (f j)) = mittel w (fun i => ∑ j, f j i) := by
  simp only [mittel, mul_sum]
  rw [sum_comm]

/-- Für jedes Eckpaar wird über alle Kontakte summiert. Strikte
Negativität der oberen Schranke für jedes Paar genügt auch am Rand,
wo einzelne Gewichte verschwinden können. -/
theorem zertifikat [Fintype J] (r : J → I → I → ℚ)
    (zerlegt : ∀ j, C (mischung w e) j = doppelt w (r j))
    (test : ∀ i k, (∑ j, schranke (fun l => Y (e l) q j) (r j i k)) < 0) :
    D (mischung w e) q < 0 := by
  have lokal (j : J) : C (mischung w e) j * sgn (Y (mischung w e) q j) =
      mittel w (fun i => mittel w (fun k =>
        r j i k * sgn (mittel w (fun l => Y (e l) q j)))) := by
    rw [zerlegt, affin]
    simp only [doppelt, mittel, sum_mul, mul_assoc]
  simp_rw [D, lokal]
  rw [kontakte]
  apply negativ w hw eins
  intro i
  rw [kontakte]
  apply negativ w hw eins
  intro k
  exact lt_of_le_of_lt (sum_le_sum (fun j _ => kontakt w hw eins _ _)) (test i k)

omit hw eins in
private theorem halb (y : I → ℚ) (c : ℚ) :
    schranke y (c / 2) = schranke y c / 2 := by
  unfold schranke
  split_ifs <;> simp [abs_div, neg_div]

/-- Praktisches Zertifikat mit dem ungeteilten symmetrischen Kreuzterm.
Bei unsicherem Vorzeichen wird erst nach Addition beider Richtungen der
Betrag gebildet. Die Eckpaare schließen die Diagonale ein. -/
theorem kreuzzertifikat [Fintype J]
    (test : ∀ i k, (∑ j, schranke (fun l => Y (e l) q j) (kreuz e j i k)) < 0) :
    D (mischung w e) q < 0 := by
  apply zertifikat w e q hw eins (symmPaar e) (symmetrisch w e)
  intro i k
  simp only [symmPaar, halb, ← sum_div]
  exact div_neg_of_neg_of_pos (test i k) (by norm_num)

/-- Dieselbe Aussage für den ursprünglichen Zustand, sobald eine positive
Skalierung als Mischung der geprüften Ecken dargestellt ist. -/
theorem vor_skalierung [Fintype J] (s : Zustand J) (t : ℚ) (ht : 0 < t)
    (darstellung : skaliert t s = mischung w e)
    (test : ∀ i k, (∑ j, schranke (fun l => Y (e l) q j) (kreuz e j i k)) < 0) :
    D s q < 0 := by
  have h := kreuzzertifikat w e q hw eins test
  rw [← darstellung, skalierung s q t ht] at h
  by_contra! hD
  exact h.not_ge (mul_nonneg (sq_nonneg t) hD)

end Research.PanelCone
