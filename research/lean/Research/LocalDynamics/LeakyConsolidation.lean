module

public import Research.LocalDynamics.Consolidation

@[expose] public section

namespace Research.LocalDynamics.LeakyConsolidation

open Consolidation (State)

/-- One uninformative window erases one unit of confirmation. -/
def towardZero (streak : ℤ) : ℤ :=
  if 0 < streak then streak - 1
  else if streak < 0 then streak + 1
  else 0

/-- A directed observation supplies two units. Upon reversal the units of
the former direction are discarded. The signed count is capped at five. -/
noncomputable def observe (streak : ℤ) (sample : Option ℝ) : ℤ :=
  match sample with
  | none => towardZero streak
  | some e =>
      if 0 < e then min 5 (max 0 streak + 2)
      else if e < 0 then max (-5) (min 0 streak - 2)
      else towardZero streak

/-- Apply E-9 only at a directed observation that reaches the threshold. -/
noncomputable def advance (state : State) (sample : Option ℝ) (gain : ℝ) : State :=
  let streak := observe state.streak sample
  let weight := match sample with
    | none => state.weight
    | some e =>
        if e ≠ 0 ∧ (streak ≤ -5 ∨ 5 ≤ streak) then IntrinsicSynapse.step state.weight e gain
        else state.weight
  ⟨weight, streak⟩

theorem silence (state : State) (gain : ℝ) :
    advance state none gain = ⟨state.weight, towardZero state.streak⟩ := rfl

theorem balanced (state : State) (gain : ℝ) :
    advance state (some 0) gain = ⟨state.weight, towardZero state.streak⟩ := by
  simp [advance, observe]

theorem streak_bounds {state : State} {sample : Option ℝ} {gain : ℝ}
    (hs : state.streak ∈ Set.Icc (-5 : ℤ) 5) :
    (advance state sample gain).streak ∈ Set.Icc (-5 : ℤ) 5 := by
  obtain ⟨hl, hh⟩ := hs
  change observe state.streak sample ∈ Set.Icc (-5 : ℤ) 5
  rcases sample with (_ | e) <;> simp only [observe, towardZero] <;> split_ifs
  all_goals constructor <;> omega

theorem weight_invariant {state : State} {sample : Option ℝ} {gain : ℝ}
    (hw : state.weight ∈ Set.Icc (0 : ℝ) 1) (hg : gain ∈ Set.Icc (0 : ℝ) 1) :
    (advance state sample gain).weight ∈ Set.Icc (0 : ℝ) 1 := by
  rcases sample with (_ | e)
  · exact hw
  · simp only [advance]
    split_ifs
    · exact IntrinsicSynapse.invariant hw hg
    · exact hw

/-- Number of directed observations in the sample, independent of magnitude. -/
noncomputable def votes (sample : Option ℝ) : ℕ :=
  match sample with
  | none => 0
  | some e => if e = 0 then 0 else 1

/-- A silence or balanced window never enlarges the count, and a directed
observation can supply at most two new units. -/
theorem vote_bound {n : ℕ} {streak : ℤ}
    (h : -(2 * (n : ℤ)) ≤ streak ∧ streak ≤ 2 * (n : ℤ)) (sample : Option ℝ) :
    observe streak sample ∈
      Set.Icc (-(2 * ((n + votes sample : ℕ) : ℤ))) (2 * ((n + votes sample : ℕ) : ℤ)) := by
  obtain ⟨hl, hh⟩ := h
  rcases sample with (_ | e)
  · simp only [observe, votes, Nat.add_zero, towardZero]
    split_ifs <;> constructor <;> omega
  · by_cases hz : e = 0
    · subst e
      simp only [observe, votes, lt_self_iff_false, ite_false, ite_true, Nat.add_zero, towardZero]
      split_ifs <;> constructor <;> omega
    · by_cases hp : 0 < e
      · simp only [observe, votes, ite_eq_right hz, ite_eq_left hp]
        constructor <;> omega
      · have hn : e < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
        simp only [observe, votes, ite_eq_right hz, ite_eq_right hp, ite_eq_left hn]
        constructor <;> omega

theorem weight_eq_when_count_small {state : State} {sample : Option ℝ} {gain : ℝ}
    (h : observe state.streak sample ∈ Set.Icc (-4 : ℤ) 4) :
    (advance state sample gain).weight = state.weight := by
  obtain ⟨hl, hh⟩ := h
  rcases sample with (_ | e)
  · rfl
  · have hg : ¬ (observe state.streak (some e) ≤ -5 ∨ 5 ≤ observe state.streak (some e)) := by
      omega
    simp [advance, hg]

noncomputable def run (state : State) (gain : ℝ) (samples : List (Option ℝ)) : State :=
  match samples with
  | [] => state
  | sample :: remaining => run (advance state sample gain) gain remaining

theorem run_protected {n : ℕ} {state : State} {gain : ℝ} {samples : List (Option ℝ)}
    (hs : -(2 * (n : ℤ)) ≤ state.streak ∧ state.streak ≤ 2 * (n : ℤ))
    (h : n + (samples.map votes).sum ≤ 2) :
    (run state gain samples).weight = state.weight := by
  induction samples generalizing state n with
  | nil => rfl
  | cons sample remaining ih =>
      have hn : n + votes sample + (remaining.map votes).sum ≤ 2 := by
        simpa [Nat.add_assoc] using h
      have hb := vote_bound hs sample
      have hc : observe state.streak sample ∈ Set.Icc (-4 : ℤ) 4 := by
        obtain ⟨hl, hh⟩ := hb
        constructor <;> omega
      exact (ih (state := advance state sample gain) (n := n + votes sample) hb hn).trans
        (weight_eq_when_count_small hc)

/-- Starting at a cleared count, an arbitrary number of gaps cannot turn two
directed observations into a weight change. -/
theorem at_most_two_unchanged (weight gain : ℝ) (samples : List (Option ℝ))
    (h : (samples.map votes).sum ≤ 2) :
    (run ⟨weight, 0⟩ gain samples).weight = weight := by
  exact run_protected (n := 0) (by norm_num) (by simpa using h)

theorem positive_gap_before_second {weight gain e₁ e₂ e₃ : ℝ}
    (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃) :
    run ⟨weight, 0⟩ gain [some e₁, none, some e₂, some e₃] =
      ⟨IntrinsicSynapse.step weight e₃ gain, 5⟩ := by
  norm_num [run, advance, observe, towardZero, h₁, h₂, h₃, h₁.ne', h₂.ne', h₃.ne']

theorem positive_gap_before_third {weight gain e₁ e₂ e₃ : ℝ}
    (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃) :
    run ⟨weight, 0⟩ gain [some e₁, some e₂, none, some e₃] =
      ⟨IntrinsicSynapse.step weight e₃ gain, 5⟩ := by
  norm_num [run, advance, observe, towardZero, h₁, h₂, h₃, h₁.ne', h₂.ne', h₃.ne']

theorem negative_gap_before_second {weight gain e₁ e₂ e₃ : ℝ}
    (h₁ : e₁ < 0) (h₂ : e₂ < 0) (h₃ : e₃ < 0) :
    run ⟨weight, 0⟩ gain [some e₁, none, some e₂, some e₃] =
      ⟨IntrinsicSynapse.step weight e₃ gain, -5⟩ := by
  norm_num [run, advance, observe, towardZero, h₁, h₂, h₃, h₁.ne, h₂.ne, h₃.ne,
    not_lt_of_ge h₁.le, not_lt_of_ge h₂.le, not_lt_of_ge h₃.le]

theorem negative_gap_before_third {weight gain e₁ e₂ e₃ : ℝ}
    (h₁ : e₁ < 0) (h₂ : e₂ < 0) (h₃ : e₃ < 0) :
    run ⟨weight, 0⟩ gain [some e₁, some e₂, none, some e₃] =
      ⟨IntrinsicSynapse.step weight e₃ gain, -5⟩ := by
  norm_num [run, advance, observe, towardZero, h₁, h₂, h₃, h₁.ne, h₂.ne, h₃.ne,
    not_lt_of_ge h₁.le, not_lt_of_ge h₂.le, not_lt_of_ge h₃.le]

end Research.LocalDynamics.LeakyConsolidation
