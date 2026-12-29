module

public import NERVA.Dynamics.BindingInteraction

/-!
# Transfer to an untrained pairing of two equivalent cues

Let K be the original cue pair, L and R replace just one of its cues,
and T replace both. The desired answer is unchanged throughout this square.
Each scalar is the score of that answer minus a fixed competitor's score.
All statements about winning are strict, so no tie convention is needed.

This is a different square from a reversal of question and assignment.
Here the correct port is constant and additivity can help extrapolation.
-/
@[expose] public section

namespace NERVA.Dynamics.CategoryTransfer

open ContextBinding

noncomputable section

/-- The value implied by zero mixed finite difference. -/
def estimate (k l r : ℝ) : ℝ := l + r - k

theorem residual (k l r t : ℝ) :
    t - estimate k l r = interaction k l r t := by
  unfold estimate interaction
  ring

/-- With an independent interaction bound, the extrapolation margin must
strictly exceed that bound for every compatible fourth point to win. -/
theorem robust_iff {k l r ε : ℝ} (hε : 0 ≤ ε) :
    (∀ t, |interaction k l r t| ≤ ε → 0 < t) ↔ ε < estimate k l r := by
  constructor
  · intro h
    specialize h (estimate k l r - ε)
    have hbound : |interaction k l r (estimate k l r - ε)| ≤ ε := by
      rw [← residual, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hε]
    exact sub_pos.mp (h hbound)
  · intro margin t bound
    rw [← residual, abs_le] at bound
    linarith

/-- Correct predictions at the three observed points do not suffice,
even when the two substitutions act additively. -/
theorem three_wins_can_fail (m : ℝ) (hm : 0 < m) :
    ∃ k l r t, m ≤ k ∧ m ≤ l ∧ m ≤ r ∧ additive k l r t ∧ t ≤ -m := by
  refine ⟨3*m, m, m, -m, ?_, le_rfl, le_rfl, ?_, le_rfl⟩
  · linarith
  · rw [additive_iff, ← residual]
    unfold estimate
    ring

/-- A sensitivity bound on each single substitution plus a mixed bound
gives a port-wise condition even if there are many competing neurons. -/
theorem preserves_winner {ι : Type*} (k l r t : ι → ℝ) (winner : ι)
    (a b ε : ℝ)
    (h : ∀ j, j ≠ winner → a + b + ε < k winner - k j)
    (hl : ∀ j, j ≠ winner → |(l winner - l j) - (k winner - k j)| ≤ a)
    (hr : ∀ j, j ≠ winner → |(r winner - r j) - (k winner - k j)| ≤ b)
    (hi : ∀ j, j ≠ winner → |interaction (k winner - k j) (l winner - l j)
      (r winner - r j) (t winner - t j)| ≤ ε) :
    ∀ j, j ≠ winner → t j < t winner := by
  intro j hj
  have ha := (abs_le.mp (hl j hj)).1
  have hb := (abs_le.mp (hr j hj)).1
  have hc := (abs_le.mp (hi j hj)).1
  unfold interaction at hc
  linarith [h j hj]

/-- The three recorded margins may themselves have measurement error. -/
theorem with_measurement_error {k l r t x y z ε δ : ℝ}
    (hk : |k-x| ≤ δ) (hl : |l-y| ≤ δ) (hr : |r-z| ≤ δ)
    (ht : |interaction k l r t| ≤ ε) :
    |t - estimate x y z| ≤ ε + 3*δ := by
  rw [← residual] at ht
  unfold estimate at *
  rw [abs_le] at *
  constructor <;> linarith

end

end NERVA.Dynamics.CategoryTransfer
