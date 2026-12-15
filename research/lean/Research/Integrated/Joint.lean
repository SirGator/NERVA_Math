module

public import Research.Ladder.Controls

@[expose] public section

/-! LR-0085. One key identifies the entire continuing session, including
configuration, both seeds, replicate and the actual history. -/
namespace Research.Integrated.Joint

open Finset Temporal.Acquisition
variable {K : Type*} [DecidableEq K]

/-- Every failure removes the same key from the candidate sessions. -/
def joint (pool : Finset K) (passed : Fin 5 → Finset K) :=
  pool \ (univ.biUnion fun i => pool \ passed i)

theorem joint_iff (pool : Finset K) (p : Fin 5 → Finset K) (k : K) :
    k ∈ joint pool p ↔ k ∈ pool ∧ ∀ i, k ∈ p i := by
  simp [joint]
  grind

theorem failure_bound (pool : Finset K) (p : Fin 5 → Finset K) :
    pool.card ≤ (joint pool p).card + ∑ i, (pool \ p i).card := by
  unfold joint
  have h := Finset.card_biUnion_le (s := univ) (t := fun i => pool \ p i)
  have := Finset.le_card_sdiff (univ.biUnion fun i => pool \ p i) pool
  omega

theorem guarantee (pool : Finset K) (p : Fin 5 → Finset K)
    (h : ∑ i, (pool \ p i).card < pool.card) : (joint pool p).Nonempty := by
  have := failure_bound pool p
  apply card_pos.mp
  omega

/-- Tightness. Each test passes in four out of five sessions. -/
theorem isolated_passes :
    ∃ p : Fin 5 → Finset (Fin 5), (∀ i, (p i).card = 4) ∧ joint univ p = ∅ := by
  refine ⟨fun i => univ.erase i,?_,?_⟩
  · intro i
    rw [card_erase_of_mem (mem_univ i)]
    simp
  · ext i
    simp only [joint_iff,notMem_empty,iff_false]
    exact fun h => notMem_erase i univ (h.2 i)

/-- Eligible cases must be grounded in the subject's own action history.
Novelty is evaluated under the same test protocol before and after. -/
def durable (own prior post later : Finset K) := own ∩ kept prior post later

theorem durable_iff (own prior post later : Finset K) (k : K) :
    k ∈ durable own prior post later ↔
      k ∈ own ∧ k ∉ prior ∧ k ∈ post ∧ k ∈ later := by
  simp [durable,kept,acquired]
  tauto

theorem exposure_bound (own prior post later : Finset K) :
    (durable own prior post later).card ≤ (acquired prior post).card := by
  exact card_le_card (fun i hi => by
    obtain ⟨_,hp,hq,_⟩ := (durable_iff _ _ _ _ i).mp hi
    exact mem_sdiff.mpr ⟨hq,hp⟩)

theorem endpoint_relearning :
    ∃ own prior post middle later : Finset ℕ,
      (durable own prior post later).Nonempty ∧ durable own prior post middle = ∅ :=
  ⟨{1},∅,{1},{2},{1},⟨1,by decide⟩,by decide⟩

end Research.Integrated.Joint
