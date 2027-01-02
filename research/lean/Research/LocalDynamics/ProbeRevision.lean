module

public import Research.LocalDynamics.EndogenousProbe

@[expose] public section

/-! E-36 lets passive contradictions suspend a learned forecast.
Only subsequent active confirmations can establish a forecast again. -/
namespace Research.LocalDynamics.ProbeRevision

inductive Contact where
  | empty | tentative | known | doubt | suspended
  deriving DecidableEq

inductive LocalReading where
  | own | other | invalid
  deriving DecidableEq

/-- False selects X and true selects Y. Missing and double readings are
both invalid. -/
abbrev Signal := Option Bool
abbrev Contacts := Contact × Contact

def localReading (side : Bool) (signal : Signal) : LocalReading :=
  match signal with
  | none => .invalid
  | some observed => if side = observed then .own else .other

def weight : Contact → ℕ
  | .empty | .suspended => 1
  | .tentative => 3
  | .known | .doubt => 5

def weights (contacts : Contacts) : ℕ × ℕ :=
  (weight contacts.1, weight contacts.2)

def probes (contacts : Contacts) : Bool :=
  EndogenousProbe.probes true (weights contacts)

def activeStep : Contact → LocalReading → Contact
  | .known, _ => .known
  | .doubt, _ => .doubt
  | .tentative, .own => .known
  | _, .own => .tentative
  | _, .other => .empty
  | .tentative, .invalid => .empty
  | contact, .invalid => contact

def passiveStep : Contact → LocalReading → Contact
  | .known, .other => .doubt
  | .doubt, .other => .suspended
  | .doubt, _ => .known
  | contact, _ => contact

def afterProbe (contacts : Contacts) (active : Signal) : Contacts :=
  if probes contacts then
    (activeStep contacts.1 (localReading false active), activeStep contacts.2 (localReading true active))
  else
    contacts

def afterPassive (contacts : Contacts) (passive : Signal) : Contacts :=
  (passiveStep contacts.1 (localReading false passive), passiveStep contacts.2 (localReading true passive))

/-- The active response is used only after an emitted probe. The passive
reading comes after the active update. -/
def visit (contacts : Contacts) (active passive : Signal) : Contacts :=
  afterPassive (afterProbe contacts active) passive

theorem quiet_visit_uses_only_passive {contacts : Contacts} (quiet : probes contacts = false)
    (active passive : Signal) :
    visit contacts active passive = afterPassive contacts passive := by
  simp [visit, afterProbe, quiet]

def xKnown : Contacts := (.known, .empty)

def xDoubt : Contacts := (.doubt, .empty)

def xSuspended : Contacts := (.suspended, .empty)

theorem first_contradiction_preserves_weights (active : Signal) :
    let next := visit xKnown active (some true)
    next = xDoubt ∧ weights next = weights xKnown ∧ probes next = false := by
  rw [quiet_visit_uses_only_passive (by decide : probes xKnown = false)]
  decide

theorem doubt_cleared_without_contradiction (active passive : Signal)
    (noContradiction : passive ≠ some true) :
    visit xDoubt active passive = xKnown := by
  rw [quiet_visit_uses_only_passive (by decide : probes xDoubt = false)]
  cases passive with
  | none => decide
  | some side =>
      cases side
      · decide
      · exact (noContradiction rfl).elim

theorem two_consecutive_contradictions_suspend (firstActive secondActive : Signal) :
    let next := visit (visit xKnown firstActive (some true)) secondActive (some true)
    next = xSuspended ∧ weights next = (1, 1) ∧ probes next = true := by
  rw [(first_contradiction_preserves_weights firstActive).1,
    quiet_visit_uses_only_passive (by decide : probes xDoubt = false)]
  decide

theorem invalid_probe_leaves_suspension_open :
    visit xSuspended none none = xSuspended ∧ probes xSuspended = true := by decide

def choice (side : Bool) : Contacts :=
  if side then (.empty, .known) else (.known, .empty)

/-- Two active replies of the same direction resolve suspension. A confirmed
old direction is recovered in the same way as a changed direction. -/
theorem two_same_direction_probes_resolve (side : Bool) :
    let first := visit xSuspended (some side) none
    let second := visit first (some side) none
    probes xSuspended = true ∧ probes first = true ∧
      second = choice side ∧ probes second = false := by
  cases side <;> decide

theorem resolved_choice_remains_quiet (side : Bool) (active : Signal) :
    probes (choice side) = false ∧ visit (choice side) active none = choice side := by
  have quiet : probes (choice side) = false := by cases side <;> decide
  refine ⟨quiet, ?_⟩
  rw [quiet_visit_uses_only_passive quiet]
  cases side <;> decide

/-- A repaired return path alone can never dislodge a settled mistake.
Without passive hints the motor stays quiet, whatever it would have sensed. -/
theorem settled_without_hints (side : Bool) (returns : List Signal) :
    returns.foldl (fun c response => visit c response none) (choice side) = choice side := by
  induction returns with
  | nil => rfl
  | cons response rest ih =>
      simp only [List.foldl_cons, (resolved_choice_remains_quiet side response).2]
      exact ih

/-- The learned-error control, in either direction. A single hint followed
by silence restores the old state. Two hints enable two corrective probes. -/
theorem corrected_from_empty (actual : Bool) :
    let start : Contacts := (.empty, .empty)
    let first := visit start (some (!actual)) none
    let learned := visit first (some (!actual)) none
    let quiet := visit learned none none
    let doubt := visit quiet none (some actual)
    let opened := visit doubt none (some actual)
    let renewed := visit opened (some actual) none
    let corrected := visit renewed (some actual) none
    probes start = true ∧ probes first = true ∧ learned = choice (!actual) ∧
      quiet = learned ∧ probes doubt = false ∧ visit doubt none none = learned ∧
      probes opened = true ∧ probes renewed = true ∧
      corrected = choice actual ∧ probes corrected = false := by
  cases actual <;> decide

/-- A passive reading can retain or lower a forecast weight. An unconfirmed
contact therefore cannot gain a forecast through passive readings alone. -/
theorem passive_does_not_increase_weight (contact : Contact) (reading : LocalReading) :
    weight (passiveStep contact reading) ≤ weight contact := by
  cases contact <;> cases reading <;> decide

/-- Only an arriving motor trace authorizes either active contact update. -/
def afterTracedProbe (contacts : Contacts) (motorTrace : Bool) (active : Signal) : Contacts :=
  if motorTrace then
    (activeStep contacts.1 (localReading false active), activeStep contacts.2 (localReading true active))
  else
    contacts

def visitWithMotorTrace (contacts : Contacts) (motorTrace : Bool)
    (active passive : Signal) : Contacts :=
  afterPassive (afterTracedProbe contacts motorTrace active) passive

theorem absent_motor_trace_skips_active (contacts : Contacts) (active : Signal) :
    afterTracedProbe contacts false active = contacts := rfl

theorem absent_motor_trace_visit_is_passive (contacts : Contacts) (active passive : Signal) :
    visitWithMotorTrace contacts false active passive = afterPassive contacts passive := rfl

theorem tentative_survives_without_motor_trace {contacts : Contacts}
    (tentative : contacts.1 = .tentative) (active passive : Signal) :
    (visitWithMotorTrace contacts false active passive).1 = .tentative := by
  rw [absent_motor_trace_visit_is_passive]
  change passiveStep contacts.1 (localReading false passive) = .tentative
  rw [tentative]
  cases localReading false passive <;> rfl

theorem correct_motor_trace_agrees_with_visit (contacts : Contacts) {motorTrace : Bool}
    (correct : motorTrace = probes contacts) (active passive : Signal) :
    visitWithMotorTrace contacts motorTrace active passive = visit contacts active passive := by
  simp [visitWithMotorTrace, afterTracedProbe, visit, afterProbe, correct]

/-- In the active time window, presence of the same single target event can
come from the direct path or from an extraneous input. -/
def singleTargetReading (side direct extraneous : Bool) : Signal :=
  if direct || extraneous then some side else none

theorem timed_single_target_alias (contacts : Contacts) (side : Bool) (passive : Signal) :
    visitWithMotorTrace contacts true (singleTargetReading side true false) passive =
      visitWithMotorTrace contacts true (singleTargetReading side false true) passive := rfl

theorem two_tagged_false_answers_confirm (side : Bool) :
    let response := singleTargetReading side false true
    let first := visitWithMotorTrace xSuspended true response none
    let second := visitWithMotorTrace first true response none
    probes xSuspended = true ∧ probes first = true ∧
      second = choice side ∧ probes second = false := by
  cases side <;> decide

theorem passive_sequence_does_not_increase_weights (contacts : Contacts) (signals : List Signal) :
    let final := signals.foldl afterPassive contacts
    weight final.1 ≤ weight contacts.1 ∧ weight final.2 ≤ weight contacts.2 := by
  induction signals generalizing contacts with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons signal rest ih =>
      obtain ⟨left, right⟩ := ih (afterPassive contacts signal)
      exact ⟨left.trans (passive_does_not_increase_weight contacts.1 (localReading false signal)),
        right.trans (passive_does_not_increase_weight contacts.2 (localReading true signal))⟩

theorem passive_only_cannot_establish_y (signals : List Signal) :
    weight (signals.foldl afterPassive xKnown).2 < 4 :=
  (passive_sequence_does_not_increase_weights xKnown signals).2.trans_lt (by decide)

end Research.LocalDynamics.ProbeRevision
