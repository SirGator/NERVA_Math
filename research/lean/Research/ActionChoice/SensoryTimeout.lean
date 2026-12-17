module

public import Mathlib

@[expose] public section

/-! One armed timeout per contact, with one subsequent candidate. Channels
represent local routing, which can distinguish a motor in two contexts.
Times at the receiver are distinct from source emissions and from later
brake delivery. -/
namespace Research.ActionChoice.SensoryTimeout

structure Pulse (Channel : Type*) where
  tick : ℕ
  channel : Channel

structure LocalHistory (Channel : Type*) where
  context : Option (Pulse Channel)
  copy : Option (Pulse Channel)
  nextCandidate : Option (Pulse Channel)
  feedback : List (Pulse Channel)

structure Timing where
  contextAge : ℕ
  guard : ℕ
  timeout : ℕ

def freshContext {Channel : Type*} (timing : Timing) (context copy : Pulse Channel) : Prop :=
  context.channel = copy.channel ∧ context.tick < copy.tick ∧
    copy.tick ≤ context.tick + timing.contextAge

def due {Channel : Type*} (timing : Timing) (copy candidate : Pulse Channel) : Prop :=
  candidate.channel = copy.channel ∧ copy.tick + timing.timeout ≤ candidate.tick

/-- Neither boundary qualifies, regardless of the later decision or brake
delivery delay. These times belong to the receiving contacts. -/
def qualifies {Channel : Type*} (timing : Timing) (copy feedback : Pulse Channel) : Prop :=
  feedback.channel = copy.channel ∧ copy.tick + timing.guard < feedback.tick ∧
    feedback.tick < copy.tick + timing.timeout

inductive Direction where
  | strengthen
  | depress
  deriving DecidableEq

open scoped Classical in
noncomputable def adjustment {Channel : Type*} (timing : Timing) (seen : LocalHistory Channel) :
    Option (ℕ × Channel × Direction) :=
  match seen.context, seen.copy, seen.nextCandidate with
  | some ctx, some copy, some next =>
    if freshContext timing ctx copy ∧ due timing copy next then
      some (next.tick, copy.channel,
        if ∀ p ∈ seen.feedback, ¬ qualifies timing copy p then .strengthen else .depress)
    else none
  | _, _, _ => none

/-- This models the brake induced by one committed absence, conditional on
the distinct inhibitory relay firing at the measured relay timestamp. -/
noncomputable def brake {Channel : Type*} (timing : Timing) (delay : ℕ)
    (relayTick : Option ℕ) (seen : LocalHistory Channel) : Option (ℕ × Channel) :=
  match adjustment timing seen, relayTick with
  | some (committed, channel, .strengthen), some tick =>
    if committed ≤ tick then some (tick + delay, channel) else none
  | _, _ => none

/-- Context freshness, an eligible next candidate, an actual later relay
spike, and absence of qualifying feedback are necessary and sufficient. -/
theorem brake_at_iff {Channel : Type*} (timing : Timing) (delay relayTick : ℕ)
    (seen : LocalHistory Channel) {ctx copy next : Pulse Channel}
    (contextSeen : seen.context = some ctx) (copySeen : seen.copy = some copy)
    (nextSeen : seen.nextCandidate = some next) :
    brake timing delay (some relayTick) seen = some (relayTick + delay, copy.channel) ↔
      (freshContext timing ctx copy ∧ due timing copy next) ∧ next.tick ≤ relayTick ∧
        ∀ p ∈ seen.feedback, ¬ qualifies timing copy p := by
  by_cases eligible : freshContext timing ctx copy ∧ due timing copy next <;>
    by_cases noFeedback : ∀ p ∈ seen.feedback, ¬ qualifies timing copy p <;>
    by_cases firedAfter : next.tick ≤ relayTick <;>
    simp only [brake, adjustment, contextSeen, copySeen, nextSeen,
      ite_eq_left, ite_eq_right, eligible, noFeedback, firedAfter] <;> simp_all

/-- Timely, matched feedback changes the committed direction and vetoes
the brake modeled from this committed absence. -/
theorem qualifying_feedback_vetoes {Channel : Type*} (timing : Timing) (delay : ℕ)
    (seen : LocalHistory Channel) {ctx copy next p : Pulse Channel}
    (contextSeen : seen.context = some ctx) (copySeen : seen.copy = some copy)
    (nextSeen : seen.nextCandidate = some next)
    (eligible : freshContext timing ctx copy ∧ due timing copy next)
    (present : p ∈ seen.feedback) (inTime : qualifies timing copy p) (relayTick : Option ℕ) :
    adjustment timing seen = some (next.tick, copy.channel, .depress) ∧
      brake timing delay relayTick seen = none := by
  have seenFeedback : ¬ (∀ p ∈ seen.feedback, ¬ qualifies timing copy p) :=
    fun absent => absent p present inTime
  have depresses : adjustment timing seen = some (next.tick, copy.channel, .depress) := by
    simp [adjustment, contextSeen, copySeen, nextSeen, eligible, seenFeedback]
  exact ⟨depresses, by simp [brake, depresses]⟩

/-- A brake armed in one routing channel leaves other channels untouched,
including a channel for a useful repetition of the same motor. -/
theorem brake_excludes_other_channel {Channel : Type*} (timing : Timing)
    (delay onset : ℕ) (relayTick : Option ℕ) (seen : LocalHistory Channel)
    {copy : Pulse Channel} (copySeen : seen.copy = some copy)
    {other : Channel} (distinct : copy.channel ≠ other) :
    brake timing delay relayTick seen ≠ some (onset, other) := by
  cases relayTick <;> cases ctx : seen.context <;> cases next : seen.nextCandidate <;>
    simp [brake, adjustment, copySeen, ctx, next]
  split <;> simp_all

/-- Physical origins are kept for the external observer. Delivery, including
loss or aliasing on the sensor path, removes those source distinctions. -/
structure PhysicalHistory (Channel : Type*) where
  fromAction : Option (Pulse Channel)
  fromOutside : Option (Pulse Channel)

def observe {Channel : Type*} (base : LocalHistory Channel)
    (deliver : Pulse Channel → Option (Pulse Channel)) (world : PhysicalHistory Channel) :
    LocalHistory Channel :=
  { base with feedback := (world.fromAction.toList ++ world.fromOutside.toList).filterMap deliver }

/-- An untransmitted physical effect is observationally equivalent to
no effect. The result holds for any deterministic local update. -/
theorem lost_effect_same_update {Channel Update : Type*} (base : LocalHistory Channel)
    (deliver : Pulse Channel → Option (Pulse Channel)) (p : Pulse Channel)
    (lost : deliver p = none) (update : LocalHistory Channel → Update) :
    update (observe base deliver ⟨some p, none⟩) =
      update (observe base deliver ⟨none, none⟩) := by
  apply congrArg update
  simp [observe, lost]

/-- A matched outside pulse is indistinguishable from an action effect
even with the same locally received copy and open gate. No common cause
driving both physical events is assumed. -/
theorem unrelated_pulse_same_update {Channel Update : Type*} (base : LocalHistory Channel)
    (deliver : Pulse Channel → Option (Pulse Channel)) (own outside : Pulse Channel)
    (same : deliver own = deliver outside) (update : LocalHistory Channel → Update) :
    update (observe base deliver ⟨some own, none⟩) =
      update (observe base deliver ⟨none, some outside⟩) := by
  apply congrArg update
  simp [observe, List.filterMap_cons, same]

end Research.ActionChoice.SensoryTimeout
