module

public import Research.ActionChoice.History

@[expose] public section

/-! LR-0086. Optional external contrasts over fixed paired starts.
The two rows refer to opposite assignments to the same alternatives.
These observations do not enter any synaptic transition. -/
namespace Research.ActionChoice.Controls

/-- A target rate within an eligible set. A zero denominator must be
reported, never treated as evidence against a target. -/
def share (hits eligible : ℕ) : Option ℚ :=
  if eligible = 0 then none else some (hits / (eligible : ℚ))

theorem undefined_iff_zero (h k : ℕ) : share h k = none ↔ k = 0 := by
  simp [share]

theorem exact_rate_order {h k r s : ℕ} (a : 0 < k) (b : 0 < s) :
    (h : ℚ) / k < (r : ℚ) / s ↔ h*s < r*k := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

/-- Fewer target actions per tick can coexist with a higher share
among actions when the exposure to other actions decreases faster. -/
theorem denominator_reversal :
    (3:ℚ)/10 < 4/10 ∧ (4:ℚ)/8 < 3/4 := by norm_num

def contrast (a b c d : ℚ) := (a-b) - (c-d)

theorem bias_cancels (a b c d u v x y : ℚ) :
    contrast (a+u+x) (b+v+x) (c+u+y) (d+v+y) = contrast a b c d := by
  unfold contrast
  ring

theorem two_preferences {a b c d : ℚ} (first : b < a) (second : c < d) :
    0 < contrast a b c d := by unfold contrast; linarith

theorem positive_without_reversal :
    0 < contrast (8/10) (2/10) (6/10) (4/10) ∧ (4:ℚ)/10 < 6/10 := by
  norm_num [contrast]

theorem robust_preference {a b x y ε : ℚ}
    (margin : 2*ε < a-b) (one : |x-a| ≤ ε) (two : |y-b| ≤ ε) :
    y < x := by
  linarith [(abs_le.mp one).1, (abs_le.mp two).2]

theorem matched_difference (a b c d : ℚ) :
    (b-a)-(d-c) = (b-d)-(a-c) := by ring

/-- Both effects happen equally often. In one arm the target has never
been tried. An effect count alone cannot identify its exposure. -/
theorem matched_effects :
    ∃ (command yoked effect : Bool → Bool), (∀ t, command t = effect t) ∧
      (∀ t, yoked t = false) ∧ effect true = true :=
  ⟨id,fun _ => false,id,fun _ => rfl,fun _ => rfl,rfl⟩

end Research.ActionChoice.Controls
