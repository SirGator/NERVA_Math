module

public import Research.LocalDynamics.IntrinsicSynapse

@[expose] public section

/-! A one-tick additive observation with externally identified arrivals.
Eligibility, tags and current contribution come from event telemetry. -/
namespace Research.LocalDynamics.TaggedEvidence

open IntrinsicSynapse

/-- In a nonrefractory tick the signed current input is the sum of its
external and recurrent parts. The previously retained voltage is excluded. -/
noncomputable def totalInnovation (external : List ℝ) (recurrent : ℝ) : ℝ :=
  external.sum + recurrent

/-- The presence of at least one external event is independent of its sum.
A refractory tick contributes no reference sample. -/
noncomputable def taggedReference (eligible : Bool) (external : List ℝ) : Option ℝ :=
  match eligible, external with
  | true, first :: rest => some (first + rest.sum)
  | _, _ => none

/-- An eligible current integration and a nonzero applied contribution are
necessary to score a tagged reference at the delayed observation. -/
noncomputable def taggedEvidence (cue : Option ℝ) (probeEligible : Bool)
    (contribution : ℝ) (external : List ℝ) : Option ℝ :=
  match cue with
  | none => none
  | some prediction =>
      if contribution = 0 then none
      else (taggedReference probeEligible external).map
        (directionalEvidence prediction contribution)

/-- If the external events and eligibility are held fixed, cutting the entire
recurrent input recovers the tagged reference at this integration boundary. -/
theorem reference_matches_cut (first : ℝ) (rest : List ℝ) :
    taggedReference true (first :: rest) = some (totalInnovation (first :: rest) 0) := by
  simp [taggedReference, totalInnovation]

theorem evidence_matches_cut (prediction contribution first : ℝ) (rest : List ℝ)
    (hc : contribution ≠ 0) :
    taggedEvidence (some prediction) true contribution (first :: rest) =
      some (directionalEvidence prediction contribution (totalInnovation (first :: rest) 0)) := by
  simp [taggedEvidence, hc, reference_matches_cut]

/-- Reclassifying the recurrent current as an external arrival preserves the
total at an otherwise identical integration boundary. -/
theorem observational_alias (first : ℝ) (rest : List ℝ) (recurrent : ℝ) :
    totalInnovation (first :: rest) recurrent =
      totalInnovation ((first + recurrent) :: rest) 0 := by
  simp [totalInnovation]
  ring

theorem tags_break_alias (first : ℝ) (rest : List ℝ) (recurrent : ℝ) (hr : recurrent ≠ 0) :
    taggedReference true (first :: rest) ≠ taggedReference true ((first + recurrent) :: rest) := by
  intro h
  have hsum := Option.some.inj h
  exact hr (by linarith only [hsum])

theorem absent_external (cue : Option ℝ) (eligible : Bool) (contribution : ℝ) :
    taggedEvidence cue eligible contribution [] = none := by
  cases cue <;> cases eligible <;> simp [taggedEvidence, taggedReference]

theorem refractory_probe (cue : Option ℝ) (contribution : ℝ) (external : List ℝ) :
    taggedEvidence cue false contribution external = none := by
  cases cue <;> simp [taggedEvidence, taggedReference]

/-- Cancellation of two recorded arrivals is a genuine zero reference,
which weakens a positive contribution that accounts for the current input. -/
theorem cancelled_external_weakens {contribution : ℝ} (hc : 0 < contribution) (external : ℝ) :
    taggedEvidence (some contribution) true contribution [external, -external] =
      some (-2 * contribution ^ 2) ∧ -2 * contribution ^ 2 < 0 := by
  constructor
  · simp [taggedEvidence, taggedReference, hc.ne', directionalEvidence_eq]
    ring
  · nlinarith only [sq_pos_of_pos hc]

/-- E-15 compares a mixed total of one half with its tagged external
component of one quarter for the same current cue. -/
theorem native_sign_reversal :
    directionalEvidence (5 / 16) (5 / 16) (totalInnovation [1 / 4] (1 / 4)) = 15 / 128 ∧
      taggedEvidence (some (5 / 16)) true (5 / 16) [1 / 4] = some (-5 / 128) := by
  norm_num [totalInnovation, taggedEvidence, taggedReference, directionalEvidence_eq]

end Research.LocalDynamics.TaggedEvidence
