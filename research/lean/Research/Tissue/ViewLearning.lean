import Mathlib

/-! One bounded optical association after allocation. A candidate needs
two agreeing transitions. Conflicting evidence blocks the extension, and
direct sensory agreement keeps precedence over the learned extension. -/
namespace Research.Tissue.ViewLearning

inductive Contact (Candidate : Type*) where
  | empty
  | pending (candidate : Candidate)
  | confirmed (candidate : Candidate)
  | conflicting

variable {Candidate : Type*} [DecidableEq Candidate]

def learn : Contact Candidate → Candidate → Contact Candidate
  | .empty, candidate => .pending candidate
  | .pending old, candidate => if old = candidate then .confirmed old else .conflicting
  | .confirmed old, candidate => if old = candidate then .confirmed old else .conflicting
  | .conflicting, _ => .conflicting

def stored : Contact Candidate → Option Candidate
  | .confirmed candidate => some candidate
  | _ => none

def response (direct : Option Candidate) (contact : Contact Candidate) : Option Candidate :=
  direct.orElse fun _ => stored contact

theorem first_observation_is_silent (candidate : Candidate) :
    stored (learn .empty candidate) = none := rfl

theorem two_observations_confirm_iff (first second expected : Candidate) :
    stored (learn (learn .empty first) second) = some expected ↔
      first = second ∧ first = expected := by
  by_cases same : first = second <;> simp [learn, stored, same]

theorem conflict_blocks_a_confirmed_contact {old candidate : Candidate} (different : old ≠ candidate)
    (further : Candidate) :
    stored (learn (learn (.confirmed old) candidate) further) = none := by
  simp [learn, stored, different]

theorem direct_evidence_is_protected (contact : Contact Candidate) (candidate learned : Candidate) :
    response (some candidate) (learn contact learned) = some candidate := rfl

theorem match_transfers_independently_of_other_fields
    {Context : Type*} (select : Context → Candidate → Bool) (context : Context)
    (candidate : Candidate) (admitted : select context candidate = true) :
    (response (none : Option Candidate) (learn (learn .empty candidate) candidate)).filter (select context) =
      some candidate := by
  simp [response, learn, stored, admitted]

def learningSource (allowRecall : Bool) (direct : Option Candidate)
    (previous : Contact Candidate) : Option Candidate :=
  if allowRecall then response direct previous else direct

def learnFrom (target : Contact Candidate) (source : Option Candidate) : Contact Candidate :=
  match source with
  | none => target
  | some candidate => learn target candidate

omit [DecidableEq Candidate] in
theorem direct_source_has_priority (allowRecall : Bool) (candidate : Candidate)
    (previous : Contact Candidate) :
    learningSource allowRecall (some candidate) previous = some candidate := by
  cases allowRecall <;> rfl

omit [DecidableEq Candidate] in
theorem recalled_source_requires_confirmation (previous : Contact Candidate) (candidate : Candidate) :
    learningSource true none previous = some candidate ↔ previous = .confirmed candidate := by
  cases previous <;> simp [learningSource, response, stored]

theorem two_recalled_observations_confirm_iff (previous : Contact Candidate) (candidate : Candidate) :
    let source := learningSource true none previous
    stored (learnFrom (learnFrom .empty source) source) = some candidate ↔
      previous = .confirmed candidate := by
  cases previous <;> simp [learningSource, response, stored, learnFrom, learn]

theorem disabling_recalled_source_prevents_learning_without_direct_evidence
    (target previous : Contact Candidate) :
    learnFrom target (learningSource false none previous) = target := rfl

theorem repeated_recall_can_preserve_a_wrong_assignment {recalled correct : Candidate}
    (wrong : recalled ≠ correct) :
    let source := learningSource true none (.confirmed recalled)
    stored (learnFrom (learnFrom .empty source) source) ≠ some correct := by
  simp [learningSource, response, stored, learnFrom, learn, wrong]

theorem source_conflict_does_not_invalidate_a_separate_contact {original conflicting : Candidate}
    (different : original ≠ conflicting) :
    let predecessor := Contact.confirmed original
    let source := learningSource true none predecessor
    let target := learnFrom (learnFrom .empty source) source
    stored (learn predecessor conflicting) = none ∧ stored target = some original := by
  simp [learningSource, response, stored, learnFrom, learn, different]

end Research.Tissue.ViewLearning
