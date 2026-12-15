module

public import Mathlib

@[expose] public section

/-! LR-0073. Two populations, two stimuli and the limitation of a common gain. -/
namespace Research.Perception.FunctionalSpecialization

def splitPreference (a b c d : ℝ) : Prop := b < a ∧ c < d

theorem uniform_impossible {a b s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ¬ splitPreference (s*a) (s*b) (t*a) (t*b) := by
  rintro ⟨u,v⟩
  exact (lt_of_mul_lt_mul_left u hs.le).not_ge (lt_of_mul_lt_mul_left v ht.le).le

theorem robust_split {a b c d ε u v w z : ℝ}
    (ac : b + 2*ε < a) (bd : c + 2*ε < d)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) (hw : |w| ≤ ε) (hz : |z| ≤ ε) :
    splitPreference (a+u) (b+v) (c+w) (d+z) := by
  rw [abs_le] at hu hv hw hz
  constructor <;> linarith

theorem tolerance_iff (a b c d ε : ℝ) (he : 0 ≤ ε) :
    (∀ u v w z : ℝ, |u| ≤ ε → |v| ≤ ε → |w| ≤ ε → |z| ≤ ε →
      splitPreference (a+u) (b+v) (c+w) (d+z)) ↔ b + 2*ε < a ∧ c + 2*ε < d := by
  constructor
  · intro h
    obtain ⟨left,right⟩ := h (-ε) ε ε (-ε) (by simp [abs_of_nonneg he])
      (abs_of_nonneg he).le (abs_of_nonneg he).le (by simp [abs_of_nonneg he])
    constructor <;> linarith
  · rintro ⟨left,right⟩ _ _ _ _ hu hv hw hz
    exact robust_split left right hu hv hw hz

end Research.Perception.FunctionalSpecialization
