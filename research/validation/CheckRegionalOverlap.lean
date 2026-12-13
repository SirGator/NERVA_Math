import Mathlib

/-!
EFR1. Zu einem Sensor gehören n Zellen. Zwei Ausfälle sollen davon
jeweils k treffen. Auf den natürlichen Zahlen entspricht 2*k - n
dem nichtnegativen Teil der Differenz. Die Aussagen betreffen nur
die Auswahl der Zellen und setzen keine Wirkung des Ausfalls voraus.
-/
namespace Research.RegionalOverlap

open Finset

variable {C I : Type*} [DecidableEq C] {U A B : Finset C} {k n : ℕ}

theorem pro_sensor (ha : A ⊆ U) (hb : B ⊆ U)
    (ka : A.card = k) (kb : B.card = k) :
    2 * k - U.card ≤ (A ∩ B).card := by
  have size := card_le_card (union_subset ha hb)
  have total := card_union_add_card_inter A B
  omega

/-- Bei vollständigem Ausfall eines belegten Sensors erzwingt die
gleiche Anzahl für die Kontrolle exakt dieselben Zellen. -/
theorem voll (h : U.Nonempty) (hb : B ⊆ U) (kb : B.card = U.card) :
    B = U ∧ ¬ Disjoint U B := by
  have eq := eq_of_subset_of_card_le hb kb.ge
  rw [eq, disjoint_iff_inter_eq_empty, inter_self]
  exact ⟨rfl, h.ne_empty⟩

/-- Das Kriterium gilt auch für eine schon vorgegebene erste Gruppe. -/
theorem disjunkt_iff (ha : A ⊆ U) :
    (∃ B ⊆ U, B.card = A.card ∧ Disjoint A B) ↔ 2 * A.card ≤ U.card := by
  constructor
  · rintro ⟨B,hb,kb,hd⟩
    have bound := pro_sensor ha hb rfl kb
    rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at bound
    omega
  · intro h
    have enough : A.card ≤ (U \ A).card := by
      rw [card_sdiff_of_subset ha]
      omega
    obtain ⟨B,hb,kb⟩ := exists_subset_card_eq enough
    exact ⟨B,fun _ hi => (mem_sdiff.mp (hb hi)).1,kb,
      disjoint_left.mpr fun _ ia ib => (mem_sdiff.mp (hb ib)).2 ia⟩

/-- Die ersten k und die letzten k Indizes erreichen die Schranke
für jede zulässige Belegung, auch bei k = 0 und k = n. -/
theorem scharf (h : k ≤ n) :
    range k ⊆ range n ∧ Ico (n-k) n ⊆ range n ∧
    (range k).card = k ∧ (Ico (n-k) n).card = k ∧
    (range k ∩ Ico (n-k) n).card = 2 * k - n := by
  have same : range k ∩ Ico (n-k) n = Ico (n-k) k := by
    ext i
    simp only [mem_inter, mem_range, mem_Ico]
    omega
  refine ⟨range_mono h,fun _ hi => mem_range.mpr (mem_Ico.mp hi).2,card_range k,?_,?_⟩
  · rw [Nat.card_Ico]
    omega
  · rw [same, Nat.card_Ico]
    omega

/-- Unterschiedliche Sensoren dürfen verschiedene Kopienzahlen und
Ausfallzahlen haben. Für die Zählung physischer Zellen wird vorausgesetzt,
dass jede Zelle höchstens einem betrachteten Sensor zugeordnet ist. -/
theorem gesamt (S : Finset I) (Z : I → Finset C) (a b : Finset C) (anzahl : I → ℕ)
    (getrennt : (S : Set I).PairwiseDisjoint Z)
    (ha : ∀ i ∈ S, (a ∩ Z i).card = anzahl i)
    (hb : ∀ i ∈ S, (b ∩ Z i).card = anzahl i) :
    (∑ i ∈ S, (2 * anzahl i - (Z i).card)) ≤ (a ∩ b).card := by
  let T (i : I) := (a ∩ Z i) ∩ (b ∩ Z i)
  have inside (i : I) : T i ⊆ Z i := fun _ h => (mem_inter.mp (mem_inter.mp h).1).2
  have split : (S : Set I).PairwiseDisjoint T := by
    intro i hi j hj ne
    exact (getrennt hi hj ne).mono (inside i) (inside j)
  calc
    _ ≤ ∑ i ∈ S, (T i).card := by
      exact sum_le_sum fun i hi =>
        pro_sensor inter_subset_right inter_subset_right (ha i hi) (hb i hi)
    _ = (S.biUnion T).card := (card_biUnion split).symm
    _ ≤ _ := by
      apply card_le_card
      intro x hx
      obtain ⟨i,_,ht⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ht).1).1,
        (mem_inter.mp (mem_inter.mp ht).2).1⟩

end Research.RegionalOverlap
