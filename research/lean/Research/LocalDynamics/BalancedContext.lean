module

public import Research.LocalDynamics.IntrinsicUncertainty

@[expose] public section

namespace Research.LocalDynamics.BalancedContext

open IntrinsicUncertainty (rowNll)

/-- The contrast for two equally weighted prefixes with original targets x and y. -/
noncomputable def contrast (ax ay bx by_ : ℝ) : ℝ :=
  (ax - ay - bx + by_) / 2

theorem mean_swapped_nll_gap_eq_contrast {Token : Type*}
    (normalizerA normalizerB : ℝ) (logitA logitB : Token → ℝ) (x y : Token) :
    (rowNll normalizerA logitA y + rowNll normalizerB logitB x) / 2 -
      (rowNll normalizerA logitA x + rowNll normalizerB logitB y) / 2 =
        contrast (logitA x) (logitA y) (logitB x) (logitB y) := by
  unfold rowNll contrast
  ring

theorem contrast_zero_for_frequency (zx zy : ℝ) :
    contrast zx zy zx zy = 0 := by
  unfold contrast
  ring

/-- Adding a constant to all target logits of a prefix cannot create context contrast. -/
theorem contrast_zero_for_prefix_bias (zx zy biasA biasB : ℝ) :
    contrast (zx + biasA) (zy + biasA) (zx + biasB) (zy + biasB) = 0 := by
  unfold contrast
  ring

theorem contrast_neg_of_reversed_assignment (ax ay bx by_ : ℝ) :
    contrast ay ax by_ bx = -contrast ax ay bx by_ := by
  unfold contrast
  ring

/-- Each prefix has a unique correct choice within the two tested targets. -/
def BothCorrect (ax ay bx by_ : ℝ) : Prop :=
  ay < ax ∧ bx < by_

theorem both_correct_iff_positive_min_margin (ax ay bx by_ : ℝ) :
    BothCorrect ax ay bx by_ ↔ 0 < min (ax - ay) (by_ - bx) := by
  simp [BothCorrect, lt_min_iff, sub_pos]

theorem both_correct_implies_positive_contrast {ax ay bx by_ : ℝ}
    (correct : BothCorrect ax ay bx by_) : 0 < contrast ax ay bx by_ := by
  obtain ⟨ha, hb⟩ := correct
  unfold contrast
  linarith only [ha, hb]

/-- The first preference can outweigh an incorrect preference in the second row. -/
theorem positive_contrast_allows_wrong_first_choice :
    contrast 3 0 2 1 = 1 ∧ ¬ BothCorrect 3 0 2 1 := by
  norm_num [contrast, BothCorrect]

end Research.LocalDynamics.BalancedContext
