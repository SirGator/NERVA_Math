module

public import Research.Perception.PulseIntegration

@[expose] public section

/-! Earliest possible timing of new suppression over an effector →
inhibitor → rival path. The path lower bound is independent of the
inhibitor's state, which may delay or prevent its response. -/
namespace Research.ActionChoice.MotorRace

/-- The two edge delays are lower bounds on elapsed ticks. The deadline
includes its current arrival batch. -/
def mayArriveBy (source toInhibitor toRival deadline : ℕ) : Prop :=
  ∃ relay arrival, source + toInhibitor ≤ relay ∧
    relay + toRival ≤ arrival ∧ arrival ≤ deadline

theorem may_arrive_by_iff (source toInhibitor toRival deadline : ℕ) :
    mayArriveBy source toInhibitor toRival deadline ↔
      source + toInhibitor + toRival ≤ deadline := by
  constructor
  · rintro ⟨relay, arrival, first, second, before⟩
    omega
  · intro bound
    exact ⟨source + toInhibitor, source + toInhibitor + toRival, le_rfl, le_rfl, bound⟩

/-- A source spike can precede its own group's quorum. Both that lead and
the gap between the candidate quorums enter the timing criterion. -/
theorem quorum_deadline_iff {source firstQuorum lead : ℕ}
    (sourceLead : source + lead = firstQuorum) (toInhibitor toRival gap : ℕ) :
    mayArriveBy source toInhibitor toRival (firstQuorum + gap) ↔
      toInhibitor + toRival ≤ lead + gap := by
  rw [may_arrive_by_iff]
  omega

/-- From rest, with a fixed relative threshold and passive retention,
one subthreshold EPSP cannot recruit the inhibitor by itself. -/
theorem single_passive_pulse_quiet {threshold impulse retention : ℝ}
    (nonnegative : 0 ≤ impulse) (weak : impulse < threshold)
    (passive : retention ≤ 1) :
    ¬ Perception.RelayAdaptation.fires threshold 0 (retention * impulse) 0 := by
  rw [Perception.RelayAdaptation.transfer_iff]
  have retained := mul_le_mul_of_nonneg_right passive nonnegative
  linarith

end Research.ActionChoice.MotorRace
