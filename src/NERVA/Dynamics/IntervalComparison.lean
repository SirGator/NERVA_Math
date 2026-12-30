module

public import NERVA.Dynamics.BindingInteraction

/-!
# Comparing responses after changing an interval

Each entry is the logit difference for equality versus inequality. Rows
index two samples, columns the same two queries. A common time-dependent
shift and separate shifts for each sample and query are allowed. The
test of a change in ordering is independent of which other output cell wins.
-/
@[expose] public section
namespace NERVA.Dynamics.ContextBinding.Interval

noncomputable section

/-- Distance between the worse match and the better non-match. -/
def gap (a b c d : ℝ) : ℝ := min a d - max b c

variable {a b c d u v w z x y p q k ε : ℝ}

/-- The common threshold is a diagnostic. The network still chooses
among all outputs with their actual activities. -/
theorem threshold_iff :
    0 < gap a b c d ↔ ∃ t : ℝ, t < a ∧ b < t ∧ c < t ∧ t < d := by
  rw [gap, sub_pos]
  constructor
  · intro h
    obtain ⟨t, h₁, h₂⟩ := exists_between h
    exact ⟨t, (lt_min_iff.mp h₂).1, (max_lt_iff.mp h₁).1,
      (max_lt_iff.mp h₁).2, (lt_min_iff.mp h₂).2⟩
  · rintro ⟨t, ha, hb, hc, hd⟩
    exact (max_lt hb hc).trans (lt_min ha hd)

theorem gap_bound (a b c d : ℝ) : 2 * gap a b c d ≤ interaction a b c d := by
  unfold gap interaction
  linarith [min_le_left a d, min_le_right a d, le_max_left b c, le_max_right b c]

/-- Best possible uniform error after fitting independent row/column
terms. Changing each entry by exactly a quarter of the interaction, with
alternating signs, achieves this error. -/
theorem fit_iff :
    (∃ x y p q : ℝ, additive x y p q ∧
      |a-x| ≤ ε ∧ |b-y| ≤ ε ∧ |c-p| ≤ ε ∧ |d-q| ≤ ε) ↔
      |interaction a b c d| / 4 ≤ ε := by
  constructor
  · rintro ⟨x, y, p, q, h, ha, hb, hc, hd⟩
    have e := perturbation ha hb hc hd
    rw [additive_iff.mp h, sub_zero] at e
    linarith
  · intro h
    let r := interaction a b c d / 4
    have hr : |r| ≤ ε := by simpa [r, abs_div] using h
    refine ⟨a-r, b+r, c+r, d-r, additive_iff.mpr ?_, ?_, ?_, ?_, ?_⟩
    · unfold r interaction
      ring
    all_goals simpa using hr

/-- If the diagonal has higher scores before the change and lower
scores afterwards, even a nonnegative common gain on the first table
plus any independent history and query shifts cannot fit the second.
The lower bound is quantitative and the error is in logit differences. -/
theorem reversal_error (hk : 0 ≤ k)
    (had : additive x y p q)
    (ha : |u-k*a-x| ≤ ε) (hb : |v-k*b-y| ≤ ε)
    (hc : |w-k*c-p| ≤ ε) (hd : |z-k*d-q| ≤ ε) :
    (k * gap a b c d + gap v u z w) / 2 ≤ ε := by
  have e := fit_iff.mp ⟨x, y, p, q, had, ha, hb, hc, hd⟩
  have before := mul_le_mul_of_nonneg_left (gap_bound a b c d) hk
  have after := gap_bound v u z w
  have neg := neg_le_abs (interaction (u-k*a) (v-k*b) (w-k*c) (z-k*d))
  unfold interaction at e before after neg
  linarith

end

end NERVA.Dynamics.ContextBinding.Interval
