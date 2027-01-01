module

public import Research.LocalDynamics.IntrinsicSynapse

@[expose] public section

namespace Research.LocalDynamics.Consolidation

/-- Stable prediction weight and a signed count of consecutive directed observations. -/
structure State where
  weight : ℝ
  streak : ℤ

/-- A missing or balanced window ends the run. A reversal starts a new run,
and three confirmations suffice to saturate the count. -/
noncomputable def observe (streak : ℤ) (sample : Option ℝ) : ℤ :=
  match sample with
  | none => 0
  | some e =>
      if 0 < e then min 3 (max 0 streak + 1)
      else if e < 0 then max (-3) (min 0 streak - 1)
      else 0

/-- The same E-9 update operates on the prediction coefficient once the local
run of compatible observations has length at least three. -/
noncomputable def advance (state : State) (sample : Option ℝ) (gain : ℝ) : State :=
  let streak := observe state.streak sample
  let weight := match sample with
    | none => state.weight
    | some e => if 3 ≤ streak.natAbs then IntrinsicSynapse.step state.weight e gain
      else state.weight
  ⟨weight, streak⟩

theorem silence (state : State) (gain : ℝ) :
    advance state none gain = ⟨state.weight, 0⟩ := rfl

theorem balanced (state : State) (gain : ℝ) :
    advance state (some 0) gain = ⟨state.weight, 0⟩ := by
  simp [advance, observe]

theorem streak_bounds (state : State) (sample : Option ℝ) (gain : ℝ) :
    (advance state sample gain).streak ∈ Set.Icc (-3 : ℤ) 3 := by
  change observe state.streak sample ∈ Set.Icc (-3 : ℤ) 3
  rcases sample with (_ | e)
  · norm_num [observe]
  · simp only [observe]
    split_ifs
    all_goals constructor <;> omega

theorem weight_invariant {state : State} {sample : Option ℝ} {gain : ℝ}
    (hw : state.weight ∈ Set.Icc (0 : ℝ) 1) (hg : gain ∈ Set.Icc (0 : ℝ) 1) :
    (advance state sample gain).weight ∈ Set.Icc (0 : ℝ) 1 := by
  rcases sample with (_ | e)
  · exact hw
  · simp only [advance]
    split_ifs with h
    · exact IntrinsicSynapse.invariant hw hg
    · exact hw

theorem reverse_positive_first {state : State} {e gain : ℝ}
    (hs : state.streak ≤ 0) (he : 0 < e) :
    advance state (some e) gain = ⟨state.weight, 1⟩ := by
  simp [advance, observe, he, max_eq_left hs]

theorem reverse_negative_first {state : State} {e gain : ℝ}
    (hs : 0 ≤ state.streak) (he : e < 0) :
    advance state (some e) gain = ⟨state.weight, -1⟩ := by
  simp [advance, observe, he, not_lt_of_ge he.le, min_eq_left hs]

theorem reverse_positive_second {state : State} {e₁ e₂ gain : ℝ}
    (hs : state.streak ≤ 0) (h₁ : 0 < e₁) (h₂ : 0 < e₂) :
    advance (advance state (some e₁) gain) (some e₂) gain = ⟨state.weight, 2⟩ := by
  rw [reverse_positive_first hs h₁]
  norm_num [advance, observe, h₂]

theorem reverse_negative_second {state : State} {e₁ e₂ gain : ℝ}
    (hs : 0 ≤ state.streak) (h₁ : e₁ < 0) (h₂ : e₂ < 0) :
    advance (advance state (some e₁) gain) (some e₂) gain = ⟨state.weight, -2⟩ := by
  rw [reverse_negative_first hs h₁]
  norm_num [advance, observe, h₂, not_lt_of_ge h₂.le]

theorem reverse_positive_third {state : State} {e₁ e₂ e₃ gain : ℝ}
    (hs : state.streak ≤ 0) (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃) :
    advance (advance (advance state (some e₁) gain) (some e₂) gain) (some e₃) gain =
      ⟨IntrinsicSynapse.step state.weight e₃ gain, 3⟩ := by
  rw [reverse_positive_second hs h₁ h₂]
  norm_num [advance, observe, h₃]

theorem reverse_negative_third {state : State} {e₁ e₂ e₃ gain : ℝ}
    (hs : 0 ≤ state.streak) (h₁ : e₁ < 0) (h₂ : e₂ < 0) (h₃ : e₃ < 0) :
    advance (advance (advance state (some e₁) gain) (some e₂) gain) (some e₃) gain =
      ⟨IntrinsicSynapse.step state.weight e₃ gain, -3⟩ := by
  rw [reverse_negative_second hs h₁ h₂]
  norm_num [advance, observe, h₃, not_lt_of_ge h₃.le]

end Research.LocalDynamics.Consolidation
