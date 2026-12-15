module

public import Mathlib

@[expose] public section

/-! LR-0073. Perturbations in a two-hypothesis comparison, with a pre-action prior. -/
namespace Research.Perception.SensorimotorPrediction

def chooses (a b u v : ℝ) := b + v < a + u

theorem prior_reversal_iff (a b u v : ℝ) :
    ¬ chooses a b u v ↔ a - b ≤ v - u := by
  unfold chooses
  push Not
  constructor <;> intro h <;> linarith

theorem discriminates_iff (a b u v s t : ℝ) :
    chooses a b u v ∧ chooses b a t s ↔ s - t < b - a ∧ b - a < u - v := by
  unfold chooses
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem common_context_impossible (a b u v d : ℝ) :
    ¬ (chooses a b u v ∧ chooses b a (v+d) (u+d)) := by
  rw [discriminates_iff]
  rintro ⟨h,k⟩
  linarith

/-- With overlap between uncertainty balls a deterministic correction
cannot handle both motor effects, even with access to the full observation. -/
theorem ambiguous_correction {X : Type*} (normal replaced : Set X)
    (overlap : (normal ∩ replaced).Nonempty) (erase : X → Bool) :
    ¬ ((∀ x ∈ normal, erase x = false) ∧ ∀ x ∈ replaced, erase x = true) := by
  obtain ⟨x,h,g⟩ := overlap
  rintro ⟨a,b⟩
  simpa [a x h] using b x g

end Research.Perception.SensorimotorPrediction
