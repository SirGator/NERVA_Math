module

public import Research.LinkStudy.Sampling

@[expose] public section

/-! LR-0086. A uniform incoming sample without replacement, with the
active subset fixed before sampling. The integer inequality also
covers degrees below three. -/
namespace Research.ActionChoice.Triples
open Finset LinkStudy.Sampling

theorem triple_bound {I : Type*} [DecidableEq I] {pool active : Finset I}
    (inside : active ⊆ pool) (d : ℕ) :
    ((powersetCard d pool).filter (fun s => 3 ≤ (s ∩ active).card)).card *
      pool.card.choose 3 ≤ pool.card.choose d * (active.card.choose 3 * d.choose 3) := by
  by_cases small : d < 3
  · have empty : ((powersetCard d pool).filter (fun s => 3 ≤ (s ∩ active).card)) = ∅ := by
      ext s
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨sel,h⟩
      exact small.not_ge (h.trans ((card_le_card inter_subset_left).trans_eq
        (mem_powersetCard.mp sel).2))
    simp [empty]
  have ok : 3 ≤ d := by omega
  let sets := fun a : Finset I => (powersetCard d pool).filter (fun s => (s ∩ a).card = 3)
  have covers : ((powersetCard d pool).filter (fun s => 3 ≤ (s ∩ active).card)) ⊆
      (powersetCard 3 active).biUnion sets := by
    intro s hs
    obtain ⟨sel,h⟩ := mem_filter.mp hs
    have nonempty : (powersetCard 3 (s ∩ active)).Nonempty := by
      rw [← card_pos,card_powersetCard]
      exact Nat.choose_pos h
    obtain ⟨a,ha⟩ := nonempty
    obtain ⟨sub,size⟩ := mem_powersetCard.mp ha
    refine mem_biUnion.mpr ⟨a,mem_powersetCard.mpr ⟨sub.trans inter_subset_right,size⟩,
      mem_filter.mpr ⟨sel,?_⟩⟩
    rw [inter_eq_right.mpr (sub.trans inter_subset_left),size]
  have each (a : Finset I) (ha : a ∈ powersetCard 3 active) :
      (sets a).card = (pool.card - 3).choose (d - 3) := by
    obtain ⟨sub,size⟩ := mem_powersetCard.mp ha
    unfold sets
    rw [exact_count (sub.trans inside) ok]
    simp [ways,size]
  have h := (card_le_card covers).trans card_biUnion_le
  rw [sum_congr rfl each,sum_const,smul_eq_mul,card_powersetCard] at h
  apply (Nat.mul_le_mul_right _ h).trans
  apply le_of_eq
  rw [mul_left_comm, Nat.choose_mul ok]
  ring

end Research.ActionChoice.Triples
