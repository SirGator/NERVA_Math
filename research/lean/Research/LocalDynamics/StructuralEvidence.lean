module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.StructuralEvidence

/-- A tested contact has task outcomes with and without its contribution.
Missing and inactive tests are represented by `none` at the update. -/
structure Verdict where
  withContact : Bool
  withoutContact : Bool

structure State where
  present : Bool
  streak : ℕ

/-- Form an absent contact when it supplies missing function. Prune a
present contact only after both arms of an active test succeed. -/
def supportsEdit (present : Bool) (verdict : Verdict) : Bool :=
  verdict.withContact &&
    (if present then verdict.withoutContact else !verdict.withoutContact)

def advance (state : State) (test : Option Verdict) : State :=
  match test with
  | none => ⟨state.present, 0⟩
  | some verdict =>
      if supportsEdit state.present verdict then
        if 3 ≤ state.streak + 1 then ⟨!state.present, 0⟩
        else ⟨state.present, state.streak + 1⟩
      else ⟨state.present, 0⟩

theorem missing_or_inactive (state : State) :
    advance state none = ⟨state.present, 0⟩ := rfl

theorem contrary_evidence_resets (state : State) (verdict : Verdict)
    (h : supportsEdit state.present verdict = false) :
    advance state (some verdict) = ⟨state.present, 0⟩ := by
  simp [advance, h]

theorem streak_bound (state : State) (test : Option Verdict) :
    (advance state test).streak ≤ 2 := by
  cases test with
  | none => simp [advance]
  | some verdict =>
      simp only [advance]
      split_ifs <;> simp_all

/-- A step below the third possible confirmation never edits the structure. -/
theorem before_threshold {state : State} (h : state.streak ≤ 1) (test : Option Verdict) :
    (advance state test).present = state.present ∧
      (advance state test).streak ≤ state.streak + 1 := by
  cases test with
  | none => simp [advance]
  | some verdict =>
      have h' : ¬ 3 ≤ state.streak + 1 := by omega
      simp only [advance, ite_eq_right h']
      split_ifs <;> simp

theorem first_unchanged (present : Bool) (test : Option Verdict) :
    (advance ⟨present, 0⟩ test).present = present :=
  (before_threshold (state := ⟨present, 0⟩) (by simp) test).1

theorem second_unchanged (present : Bool) (first second : Option Verdict) :
    (advance (advance ⟨present, 0⟩ first) second).present = present := by
  have h := before_threshold (state := ⟨present, 0⟩) (by simp) first
  exact (before_threshold h.2 second).1.trans h.1

theorem three_confirmations {present : Bool} {v₁ v₂ v₃ : Verdict}
    (h₁ : supportsEdit present v₁ = true) (h₂ : supportsEdit present v₂ = true)
    (h₃ : supportsEdit present v₃ = true) :
    advance (advance (advance ⟨present, 0⟩ (some v₁)) (some v₂)) (some v₃) =
      ⟨!present, 0⟩ := by
  simp [advance, h₁, h₂, h₃]

theorem third_forms :
    let beneficial : Option Verdict := some ⟨true, false⟩
    advance (advance (advance ⟨false, 0⟩ beneficial) beneficial) beneficial =
      ⟨true, 0⟩ := rfl

theorem third_prunes :
    let dispensable : Option Verdict := some ⟨true, true⟩
    advance (advance (advance ⟨true, 0⟩ dispensable) dispensable) dispensable =
      ⟨false, 0⟩ := rfl

/-- Either retained path suffices for the task. This exposes the interaction
that a same-state test of each candidate would miss. -/
def redundantCorrect (first second : Bool) : Bool := first || second

theorem independent_cuts_can_fail_jointly :
    redundantCorrect true true = true ∧ redundantCorrect false true = true ∧
      redundantCorrect true false = true ∧ redundantCorrect false false = false := by decide

/-- Re-test the second cut on the result of the first accepted cut. -/
def sequentialCuts (first second : Bool) : Bool × Bool :=
  let first' := if redundantCorrect first second &&
      redundantCorrect false second then false else first
  let second' := if redundantCorrect first' second &&
      redundantCorrect first' false then false else second
  (first', second')

theorem sequential_cuts_keep_correct {first second : Bool}
    (h : redundantCorrect first second = true) :
    redundantCorrect (sequentialCuts first second).1 (sequentialCuts first second).2 = true := by
  cases first <;> cases second <;> simp_all [redundantCorrect, sequentialCuts]

theorem sequential_redundant_witness : sequentialCuts true true = (false, true) := by decide

end Research.LocalDynamics.StructuralEvidence
