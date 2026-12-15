module

public import Research.LinkStudy.Sampling

@[expose] public section

/-! LR-0082. Finite cue sets. The rival set can be a single competing cue
or the union of all alternatives. Removing a cue element differs from
deleting a downstream response or cutting an internal connection. -/
namespace Research.LinkStudy.Overlap
open Finset

abbrev Cells := Finset ℕ

def remaining (a rivals lost : Cells) := ((a \ lost) \ rivals).card

def guarantee (a rivals : Cells) (d m : ℕ) :=
  ∀ lost ⊆ a, lost.card ≤ d → m ≤ remaining a rivals lost

theorem swap_removals (a rivals lost : Cells) :
    (a \ lost) \ rivals = (a \ rivals) \ lost := by
  ext x
  simp only [mem_sdiff]
  tauto

theorem lower (a rivals lost : Cells) {d : ℕ} (limit : lost.card ≤ d) :
    (a \ rivals).card - d ≤ remaining a rivals lost := by
  rw [remaining,swap_removals]
  exact (Nat.sub_le_sub_left limit _).trans (le_card_sdiff _ _)

theorem attained (a rivals : Cells) (d : ℕ) :
    ∃ lost ⊆ a, lost.card ≤ d ∧ remaining a rivals lost = (a \ rivals).card - d := by
  obtain ⟨lost,sub,size⟩ :=
    le_card_iff_exists_subset_card.mp (min_le_right d (a \ rivals).card)
  refine ⟨lost,sub.trans sdiff_subset,by omega,?_⟩
  rw [remaining,swap_removals,card_sdiff_of_subset sub,size]
  omega

theorem guarantee_iff (a rivals : Cells) (d m : ℕ) :
    guarantee a rivals d m ↔ m = 0 ∨ (a ∩ rivals).card + d + m ≤ a.card := by
  have split := card_sdiff_add_card_inter a rivals
  constructor
  · intro h
    obtain ⟨lost,sub,cap,tight⟩ := attained a rivals d
    have := h lost sub cap
    omega
  · intro h lost _ cap
    exact le_trans (by omega : m ≤ (a \ rivals).card - d) (lower a rivals lost cap)

theorem sixteen {a rivals : Cells} (size : a.card = 16) :
    (guarantee a rivals 0 4 ↔ (a ∩ rivals).card ≤ 12) ∧
    (guarantee a rivals 4 4 ↔ (a ∩ rivals).card ≤ 8) ∧
    (guarantee a rivals 4 1 ↔ (a ∩ rivals).card ≤ 11) := by
  simp only [guarantee_iff]
  omega

/-- All subsets of retained cue positions of size n-d are counted once.
The sample is uniformly drawn if these subsets have equal weight. -/
theorem retained_count (a rivals : Cells) (d m : ℕ) :
    ((powersetCard (a.card-d) a).filter (fun s => m ≤ (s \ rivals).card)).card =
      Sampling.favorable a.card (a \ rivals).card (a.card-d) m := by
  rw [← Sampling.threshold_count (sdiff_subset : a \ rivals ⊆ a)]
  congr 1
  apply filter_congr
  intro s h
  have sub := (mem_powersetCard.mp h).1
  rw [← inter_sdiff_assoc, inter_eq_left.mpr sub]

def score (responders target : Cells) := (responders ∩ target).card

theorem strict_iff {a b s : Cells} (only : s ⊆ a) :
    score s b < score s a ↔ 1 ≤ (s \ b).card := by
  have split := card_sdiff_add_card_inter s b
  rw [score,score, inter_eq_left.mpr only]
  omega

/-- Total quota and strict dominance in the idealized case where
the measured response is exactly the surviving input set. -/
theorem ideal_gate (a b : Cells) (d q : ℕ) :
    (∀ lost ⊆ a, lost.card ≤ d → q ≤ score (a \ lost) a ∧
      score (a \ lost) b < score (a \ lost) a) ↔
    (q = 0 ∨ d+q ≤ a.card) ∧ (a ∩ b).card+d+1 ≤ a.card := by
  have own (lost : Cells) : score (a \ lost) a = remaining a ∅ lost := by
    simp [score, remaining]
  have split : (∀ lost ⊆ a, lost.card ≤ d → q ≤ score (a \ lost) a ∧
      score (a \ lost) b < score (a \ lost) a) ↔
      guarantee a ∅ d q ∧ guarantee a b d 1 := by
    simp_rw [strict_iff (sdiff_subset : a \ _ ⊆ a),own]
    simp only [guarantee,remaining]
    grind
  rw [split,guarantee_iff,guarantee_iff]
  simp

/-- Pairwise margins do not require a carrier that is private against
all alternatives at once. There is one shared position per rival. -/
theorem no_common_private :
    ∃ a b c e : Cells, score a a = 3 ∧ score a b = 1 ∧ score a c = 1 ∧
      score a e = 1 ∧ a \ (b ∪ c ∪ e) = ∅ :=
  ⟨{0,1,2},{0,3,4},{1,5,6},{2,7,8},by decide⟩

/-- The same three pairwise overlaps as above, but two private locations. -/
theorem same_pairwise :
    ∃ a b c e : Cells, score a a = 3 ∧ score a b = 1 ∧ score a c = 1 ∧
      score a e = 1 ∧ (a \ (b ∪ c ∪ e)).card = 2 :=
  ⟨{0,1,2},{0,3,4},{0,5,6},{0,7,8},by decide⟩

end Research.LinkStudy.Overlap
