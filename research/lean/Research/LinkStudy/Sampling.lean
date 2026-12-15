module

public import Mathlib

@[expose] public section

/-! LR-0081 and LR-0082. Exact finite counting for one uniformly sampled
subset, without replacement. No independence across neurons or time. -/
namespace Research.LinkStudy.Sampling

open Finset
variable {α : Type*} [DecidableEq α] {pool marked : Finset α}

def ways (n m k j : ℕ) := m.choose j * (n-m).choose (k-j)

/-- Partition the sample into the selected marked elements and the rest.
The j ≤ k hypothesis matters because Nat subtraction saturates at zero. -/
theorem exact_count (inside : marked ⊆ pool) {k j : ℕ} (possible : j ≤ k) :
    ((powersetCard k pool).filter (fun s => (s ∩ marked).card = j)).card =
      ways pool.card marked.card k j := by
  unfold ways
  rw [← card_sdiff_of_subset inside, ← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_bij (fun s _ => (s ∩ marked, s \ marked))
  · intro s hs
    obtain ⟨sel,m⟩ := mem_filter.mp hs
    obtain ⟨le,size⟩ := mem_powersetCard.mp sel
    have := card_sdiff_add_card_inter s marked
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,m⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff le (Subset.refl _),by dsimp; omega⟩⟩
  · intro a _ b _ h
    obtain ⟨x,y⟩ := Prod.mk.inj h
    exact (sdiff_union_inter a marked).symm.trans (by rw [x,y,sdiff_union_inter])
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨sub,na⟩ := mem_powersetCard.mp ha
    obtain ⟨rest,nb⟩ := mem_powersetCard.mp hb
    have dis : Disjoint a b := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (rest y)).2 (sub x)
    have meet : (a ∪ b) ∩ marked = a := by
      ext z
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun k => (mem_sdiff.mp (rest k)).2 h.2),
        fun h => ⟨Or.inl h,sub h⟩⟩
    have drop : (a ∪ b) \ marked = b := by
      ext z
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left (fun k => h.2 (sub k)),
        fun h => ⟨Or.inr h,(mem_sdiff.mp (rest h)).2⟩⟩
    refine ⟨a ∪ b,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset
      (sub.trans inside) (rest.trans sdiff_subset),?_⟩,by rw [meet,na]⟩,by rw [meet,drop]⟩
    rw [card_union_of_disjoint dis,na,nb]
    omega

theorem none_selected (inside : marked ⊆ pool) (k : ℕ) :
    ((powersetCard k pool).filter (fun s => (s ∩ marked).card = 0)).card =
    (pool.card - marked.card).choose k := by
  rw [exact_count inside (Nat.zero_le _)]
  simp [ways]

theorem one_position {x : α} (member : x ∈ pool) (k : ℕ) :
    ((powersetCard (k+1) pool).filter (fun s => x ∈ s)).card =
      (pool.card-1).choose k := by
  have eq := exact_count (singleton_subset_iff.mpr member) (show 1 ≤ k+1 by omega)
  have cond (s : Finset α) : (s ∩ {x}).card = 1 ↔ x ∈ s := by
    by_cases h : x ∈ s <;> simp [h]
  simpa [ways, cond] using eq

/-- The arithmetic mean of the marked count times the number of eligible
sources equals k times the number marked. This integer form avoids division. -/
theorem first_moment (inside : marked ⊆ pool) (k : ℕ) :
    pool.card * (∑ s ∈ powersetCard k pool, (s ∩ marked).card) =
      pool.card.choose k * (k * marked.card) := by
  have count (s : Finset α) :
      (s ∩ marked).card = ∑ x ∈ marked, if x ∈ s then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext x
    simp [and_comm]
  simp_rw [count]
  rw [sum_comm]
  cases k with
  | zero => simp
  | succ k =>
    have bySlot (x : α) (h : x ∈ marked) :
        (∑ s ∈ powersetCard (k+1) pool, if x ∈ s then 1 else 0 : ℕ) =
        (pool.card-1).choose k := by
      rw [← card_filter]
      exact one_position (inside h) k
    rw [sum_congr rfl bySlot]
    simp only [sum_const, smul_eq_mul]
    cases he : pool.card with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one,mul_left_comm, Nat.add_one_mul_choose_eq]
      ring

def favorable (n m k q : ℕ) :=
  ∑ j ∈ (range (k+1)).filter (q ≤ ·), ways n m k j

theorem threshold_count (inside : marked ⊆ pool) (k q : ℕ) :
    ((powersetCard k pool).filter (fun s => q ≤ (s ∩ marked).card)).card =
      favorable pool.card marked.card k q := by
  unfold favorable
  let hit := fun s : Finset α => (s ∩ marked).card
  let accepted := (range (k+1)).filter (q ≤ ·)
  have eq : ((powersetCard k pool).filter fun s => q ≤ hit s) =
      ((powersetCard k pool).filter fun s => hit s ∈ accepted) := by
    ext s
    simp only [mem_filter, accepted, mem_range]
    constructor
    · rintro ⟨h,ok⟩
      have bound : hit s ≤ k := (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp h).2
      exact ⟨h,Nat.lt_succ_iff.mpr bound,ok⟩
    · exact fun h => ⟨h.1,h.2.2⟩
  rw [eq,← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl fun j hj => exact_count inside
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1))

end Research.LinkStudy.Sampling
