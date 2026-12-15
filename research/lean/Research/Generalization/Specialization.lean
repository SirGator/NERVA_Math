module

public import Mathlib

@[expose] public section

namespace Research.Generalization.Specialization

variable {State Input : Type*}

/-- If both the initial state and every driven update respect a swap of
cells, a deterministic history cannot differentiate that pair. -/
theorem swap_preserved (swap : State → State) (step : State → Input → State)
    (respects : ∀ s i, swap (step s i) = step (swap s) i)
    (xs : List Input) {initial : State} (same : swap initial = initial) :
    swap (xs.foldl step initial) = xs.foldl step initial := by
  induction xs generalizing initial with
  | nil => exact same
  | cons i rest ih =>
    exact ih (by rw [respects, same])

theorem equal_readouts {swap : State → State} {s : State} (left right : State → ℝ)
    (coupled : ∀ x, left (swap x) = right x) (same : swap s = s) : left s = right s := by
  simpa only [same] using coupled s

/-- Equal group size and an equal number of affected contacts do not
imply an equal current loss. Two one-contact sources suffice. -/
theorem equal_count_different_effect (gap : ℝ) (positive : 0 < gap) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * 1 - b * 1 = gap := by
  exact ⟨gap + 1, 1, by linarith, by norm_num, by ring⟩

/-- A double dissociation is robust to a uniformly bounded readout
perturbation, provided both preferences have a strict margin. -/
theorem preference_stable {a b e f ε : ℝ} (pos : ε < a) (neg : b < -ε)
    (da : |e| ≤ ε) (db : |f| ≤ ε) : 0 < a + e ∧ b + f < 0 := by
  constructor <;> linarith [(abs_le.mp da).1, (abs_le.mp db).2]

end Research.Generalization.Specialization
