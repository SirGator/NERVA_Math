import Mathlib

/-!
H196. Lokale Spur für eine einzelne Bahn im beobachteten Fenster.
Die Markierung liest die Beiträge und den lokalen Impuls. Die
Gegenrechnung lässt ausgewählte Summanden aus und schreibt nichts
in die Gewichte zurück. Sie betrifft ausschließlich die Rate bei
unveränderten übrigen Beiträgen. Eine Motorwahl folgt daraus nicht.
-/
namespace Research.WaitTrace
open Finset

variable {J : Type} (t : J → ℤ)

def beitraege (n : ℕ) (C x sx : J → ℤ) (j : J) : ℤ :=
  C j * Int.sign ((n : ℤ) * x j - sx j)

def betrag (A : Finset J) := ∑ j ∈ A, |t j|

variable [Fintype J]

def strom := ∑ j, t j

def spur (feuert : Bool) :=
  univ.filter fun j => feuert = true ∧ strom t < 0 ∧ t j < 0

theorem markiert (feuert : Bool) (j : J) :
    j ∈ spur t feuert ↔ feuert = true ∧ strom t < 0 ∧ t j < 0 := by
  simp [spur]

theorem leer (feuert : Bool) (h : feuert = false ∨ 0 ≤ strom t) :
    spur t feuert = ∅ := by
  ext j
  rcases h with h | h
  · simp [markiert, h]
  · simp [markiert, not_lt.mpr h]

/-- Sind Beiträge und lokaler Impuls gleich, markiert die Regel
dieselben Kontakte. Kein Leser der Markierung allein kann in beiden
Fällen die jeweils verschiedene Anforderung rekonstruieren. -/
theorem ununterscheidbar {A R : Type} (werte : A → J → ℤ) (feuert : A → Bool)
    (soll : A → R) (a b : A) (ht : ∀ j, werte a j = werte b j)
    (hf : feuert a = feuert b) (hs : soll a ≠ soll b) :
    let M := fun i => spur (werte i) (feuert i)
    M a = M b ∧ ¬ ∃ lesen : Finset J → R, lesen (M a) = soll a ∧ lesen (M b) = soll b := by
  have eq : spur (werte a) (feuert a) = spur (werte b) (feuert b) := by
    rw [funext ht, hf]
  refine ⟨eq, ?_⟩
  rintro ⟨lesen, ha, hb⟩
  exact hs (ha.symm.trans ((congrArg lesen eq).trans hb))

variable [DecidableEq J]

def ohne (A : Finset J) := ∑ j ∈ univ \ A, t j

theorem ausblenden {A : Finset J} (h : A ⊆ spur t true) :
    ohne t A = strom t + betrag t A := by
  have neg : betrag t A = -(∑ j ∈ A, t j) := by
    rw [betrag, ← sum_neg_distrib]
    exact sum_congr rfl fun j hj => abs_of_neg ((markiert t true j).mp (h hj)).2.2
  have total := sum_sdiff (f := t) (subset_univ A)
  rw [ohne, strom, neg, ← total]
  omega

/-- Gleichheit mit null erreicht bereits die langsame Rate. -/
theorem wechsel {A : Finset J} (h : A ⊆ spur t true) :
    0 ≤ ohne t A ↔ -strom t ≤ betrag t A := by
  rw [ausblenden t h]
  omega

theorem einzeln (j : J) (h : j ∈ spur t true) :
    0 ≤ ohne t {j} ↔ -strom t ≤ |t j| := by
  simpa [betrag] using wechsel t (singleton_subset_iff.mpr h)

theorem alle (hi : strom t < 0) : 0 ≤ ohne t (spur t true) := by
  apply sum_nonneg
  intro j hj
  exact le_of_not_gt fun h => (mem_sdiff.mp hj).2 ((markiert t true j).mpr ⟨rfl, hi, h⟩)

/-- Bei gleich großen Beträgen ist jede Reihenfolge zulässig. -/
def groesste (A : Finset J) :=
  A ⊆ spur t true ∧ ∀ i ∈ A, ∀ j ∈ spur t true, j ∉ A → |t j| ≤ |t i|

theorem auswahl (k : ℕ) (hk : k ≤ (spur t true).card) :
    ∃ A : Finset J, A.card = k ∧ groesste t A := by
  induction k with
  | zero => exact ⟨∅, rfl, empty_subset _, by simp⟩
  | succ k ih =>
    obtain ⟨A, ha, hsub, htop⟩ := ih (by omega)
    have hn : (spur t true \ A).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hsub]
      omega
    obtain ⟨i, hi, hmax⟩ := exists_max_image _ (fun j => |t j|) hn
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hi
    refine ⟨insert i A, by rw [card_insert_of_notMem hout, ha],
      insert_subset_iff.mpr ⟨hin, hsub⟩, ?_⟩
    intro p hp j hj hnot
    have out : j ∉ A := fun h => hnot (mem_insert_of_mem h)
    rcases mem_insert.mp hp with rfl | hp
    · exact hmax j (mem_sdiff.mpr ⟨hj, out⟩)
    · exact htop p hp j hj out

/-- Beim Vergleich zweier Auswahlen fallen die gemeinsamen Kontakte
weg. Jeder verbleibende Summand aus B ist höchstens so groß wie
jeder verbleibende aus A. Zudem verbleiben in B höchstens so viele. -/
theorem maximal {A B : Finset J} (ha : groesste t A) (hb : B ⊆ spur t true)
    (hk : B.card ≤ A.card) : betrag t B ≤ betrag t A := by
  rw [betrag, betrag, ← sub_nonneg, ← sum_sdiff_sub_sum_sdiff, sub_nonneg]
  by_cases hn : (B \ A).Nonempty
  · obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun i => |t i|) hn
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hj
    calc
      _ ≤ ∑ _i ∈ B \ A, |t j| := sum_le_sum hmax
      _ ≤ ∑ _i ∈ A \ B, |t j| := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_sdiff_le_card_sdiff_iff.mpr hk)) (abs_nonneg _)
      _ ≤ _ := sum_le_sum fun i hi => ha.2 i (mem_sdiff.mp hi).1 j (hb hin) hout
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
    exact sum_nonneg fun _ _ => abs_nonneg _

theorem budget {A : Finset J} (ha : groesste t A) :
    (∃ B ⊆ spur t true, B.card ≤ A.card ∧ 0 ≤ ohne t B) ↔ -strom t ≤ betrag t A := by
  constructor
  · rintro ⟨B, hb, hk, h⟩
    exact ((wechsel t hb).mp h).trans (maximal t ha hb hk)
  · exact fun h => ⟨A, ha.1, le_rfl, (wechsel t ha.1).mpr h⟩

/-- Die k größten Beiträge nach Betrag reichen aus und die k−1
größten reichen noch nicht. Genau dann ist k die kleinste Zahl
markierter Kontakte, mit der die Nullschwelle erreichbar ist. -/
theorem minimal {A P : Finset J} (ha : groesste t A) (hp : groesste t P)
    (hk : P.card + 1 = A.card) :
    (0 ≤ ohne t A ∧ ∀ B ⊆ spur t true, 0 ≤ ohne t B → A.card ≤ B.card) ↔
      -strom t ≤ betrag t A ∧ betrag t P < -strom t := by
  rw [wechsel t ha.1, ← not_le, ← budget t hp]
  constructor
  · rintro ⟨h, hmin⟩
    refine ⟨h, ?_⟩
    rintro ⟨B, hb, hc, h⟩
    have := hmin B hb h
    omega
  · rintro ⟨h, hmin⟩
    refine ⟨h, ?_⟩
    intro B hb h
    exact le_of_not_gt fun hc => hmin ⟨B, hb, by omega, h⟩

end Research.WaitTrace
