module

public import Mathlib

@[expose] public section

/-! A local linear effect model, with the original impulse retained during
the cancelling action. The bounds do not assert reversibility of a GUI. -/
namespace Research.Generalization.ErrorCorrection

variable {State Key : Type*} [AddCommGroup State]

theorem cancel_retry_iff (effect : Key → State) (initial : State) (bad undo want : Key) :
    initial + effect bad + effect undo + effect want = initial + effect want ↔
      effect undo = -effect bad := by
  rw [add_left_inj, add_assoc, add_eq_left, eq_neg_iff_add_eq_zero, add_comm (effect undo)]

theorem universal_inverse_iff (effect : Key → State) (initial : State) (want : Key) :
    (∀ bad, ∃ undo, initial + effect bad + effect undo + effect want = initial + effect want) ↔
      ∀ x ∈ Set.range effect, -x ∈ Set.range effect := by
  simp only [cancel_retry_iff]
  constructor
  · rintro h _ ⟨bad, rfl⟩
    exact h bad
  · intro bad k
    exact bad (effect k) ⟨k, rfl⟩

theorem append_counterexample :
    ¬ ∃ undo : ℕ, (0 : ℤ) + (1 : ℤ) + (undo : ℤ) + 2 = 0 + 2 := by
  rintro ⟨_, h⟩
  omega

/-- A fixed agreement gate can separate *all* normal samples from *all*
substitutions precisely when the best wrong score is below the worst right
score (extrema are attained on the nonempty measurement sets). -/
theorem threshold_exists_iff (wrongMax rightMin : ℝ) :
    (∃ t, wrongMax < t ∧ t ≤ rightMin) ↔ wrongMax < rightMin := by
  constructor
  · rintro ⟨_, h, k⟩
    exact h.trans_le k
  · exact fun h => ⟨_, h, le_rfl⟩

theorem weak_inverse_error (bad undo want : ℝ) (ε : ℝ) (h : |bad + undo| ≤ ε) :
    |(bad + undo + want) - want| ≤ ε := by simpa using h

end Research.Generalization.ErrorCorrection
