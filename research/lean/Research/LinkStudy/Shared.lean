module

public import Research.LinkStudy.Overlap

@[expose] public section

/-! LR-0082. Comparing scores on a fixed response and changing the
delivered charge in training are different operations. -/
namespace Research.LinkStudy.Shared
open Overlap Finset

theorem split (s : Cells) {core own : Cells} (separate : Disjoint core own) :
    score s (core ∪ own) = score s core + score s own := by
  unfold score
  rw [inter_union_distrib_left]
  exact card_union_of_disjoint (separate.mono inter_subset_right inter_subset_right)

theorem invariant_rank (s : Cells) {core a b : Cells}
    (sa : Disjoint core a) (sb : Disjoint core b) :
    score s (core ∪ b) < score s (core ∪ a) ↔ score s b < score s a := by
  rw [split s sa,split s sb]
  omega

theorem quota (s : Cells) {core a : Cells} (sa : Disjoint core a) (q : ℕ) :
    q ≤ score s (core ∪ a) ↔ q - score s core ≤ score s a := by
  rw [split s sa]
  omega

theorem one_private_suffices :
    ∃ core a b s : Cells, Disjoint core a ∧ Disjoint core b ∧
      4 ≤ score s (core ∪ a) ∧ score s (core ∪ b) < score s (core ∪ a) ∧
      score s a = 1 :=
  ⟨{0,1,2},{3},{4},{0,1,2,3},by decide⟩

theorem full_overlap {State Output : Type*} (process : State → Cells → Output)
    (state : State) (a b : Cells) (equal : a.card = b.card)
    (overlap : (a ∩ b).card = a.card) : process state a = process state b := by
  have ha := eq_of_subset_of_card_le inter_subset_left overlap.ge
  have hb := eq_of_subset_of_card_le inter_subset_right (equal ▸ overlap.ge)
  exact congrArg (process state) (ha.symm.trans hb)

theorem dose_removed (size common w : ℚ) :
    size*w - (size-common)*w = common*w := by ring

theorem compensated_iff {size common : ℚ} (somePrivate : common < size) (w v : ℚ) :
    (size-common)*v = size*w ↔ v = size*w/(size-common) := by
  rw [eq_div_iff (sub_pos.mpr somePrivate).ne',mul_comm v]

theorem amplified {size common w : ℚ} (somePrivate : common < size)
    (nonempty : 0 < common) (positive : 0 < w) :
    w < size*w/(size-common) := by
  rw [lt_div_iff₀ (sub_pos.mpr somePrivate)]
  nlinarith [mul_pos nonempty positive]

theorem no_compensation {size w : ℚ} (n : 0 < size) (drive : 0 < w) :
    ¬ ∃ v, (size-size)*v = size*w := by
  simp [(mul_pos n drive).ne]

/-- At threshold 1, equal total positive charge can recruit zero or one
cell even in the two independent linear summation compartments. -/
theorem equal_charge :
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b = c+d ∧
      a < 1 ∧ b < 1 ∧ 1 ≤ c ∧ d < 1 :=
  ⟨3/4,3/4,1,1/2, by norm_num⟩

end Research.LinkStudy.Shared
