module

public import Research.ActionChoice.MotorRace

@[expose] public section

/-! A passive one-cell prefix between a common snapshot and an audited
decision batch. Index packets individually to retain multiplicity.
Earlier resets, refractoriness and changes of effective threshold are
outside the passive comparison. -/
namespace Research.ActionChoice.MotorInput

open Perception.RelayAdaptation

noncomputable section

/-- Only new packets not already integrated into the snapshot enter
this sum. A packet at the decision timestamp contributes at age zero. -/
def packetAt (retention : ℕ → ℝ) (arrival deadline : ℕ) (magnitude : ℝ) : ℝ :=
  if arrival ≤ deadline then retention (deadline - arrival) * magnitude else 0

def packetMass {Packet : Type*} (packets : Finset Packet) (arrival : Packet → ℕ)
    (strength : Packet → ℝ) (retention : ℕ → ℝ) (deadline : ℕ) : ℝ :=
  ∑ p ∈ packets, packetAt retention (arrival p) deadline (strength p)

theorem late_packet_zero (retention : ℕ → ℝ) {arrival deadline : ℕ} (magnitude : ℝ)
    (late : deadline < arrival) : packetAt retention arrival deadline magnitude = 0 := by
  simp [packetAt, not_le.mpr late]

/-- Altering packets that stay late in both alternatives cannot change
the mass at the earlier decision. -/
theorem mass_eq_until_deadline {Packet : Type*} (packets : Finset Packet)
    (a b : Packet → ℕ) (u v : Packet → ℝ) (retention : ℕ → ℝ) (deadline : ℕ)
    (same : ∀ p ∈ packets, a p ≤ deadline ∨ b p ≤ deadline →
      a p = b p ∧ u p = v p) :
    packetMass packets a u retention deadline = packetMass packets b v retention deadline := by
  unfold packetMass
  apply Finset.sum_congr rfl
  intro p hp
  by_cases eligible : a p ≤ deadline ∨ b p ≤ deadline
  · rcases same p hp eligible with ⟨when, amount⟩
    rw [when, amount]
  · have lateA : deadline < a p := lt_of_not_ge (fun h => eligible (Or.inl h))
    have lateB : deadline < b p := lt_of_not_ge (fun h => eligible (Or.inr h))
    rw [late_packet_zero retention _ lateA, late_packet_zero retention _ lateB]

theorem same_tick_mass {Packet : Type*} (packets : Finset Packet)
    (arrival : Packet → ℕ) (strength : Packet → ℝ) (retention : ℕ → ℝ) (deadline : ℕ)
    (atZero : retention 0 = 1) (batch : ∀ p ∈ packets, arrival p = deadline) :
    packetMass packets arrival strength retention deadline = ∑ p ∈ packets, strength p := by
  unfold packetMass
  apply Finset.sum_congr rfl
  intro p hp
  simp [packetAt, batch p hp, atZero]

/-- Scaling a fixed packet list at fixed timestamps scales its retained
mass. This says nothing about changes to feedback packets in a live fork. -/
theorem mass_scale {Packet : Type*} (packets : Finset Packet)
    (arrival : Packet → ℕ) (strength : Packet → ℝ) (retention : ℕ → ℝ)
    (deadline : ℕ) (gain : ℝ) :
    packetMass packets arrival (fun p => gain * strength p) retention deadline =
      gain * packetMass packets arrival strength retention deadline := by
  unfold packetMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases inTime : arrival p ≤ deadline
  · simp [packetAt, inTime]
    ring
  · simp [packetAt, inTime]

/-- The common residual and fixed background are already in carry.
Excitation and inhibition are passively retained magnitudes at this
one batch. Equality to the remaining margin suffices for a spike. -/
theorem survives_iff (base fast carry excitation fixedInhibition extraInhibition : ℝ) :
    fires base fast (carry + excitation) (fixedInhibition + extraInhibition) ↔
      extraInhibition ≤ carry + excitation - base - fast - fixedInhibition := by
  rw [transfer_iff]
  constructor <;> intro h <;> linarith

/-- The general packet sum specializes to the existing two-impulse
formula when the second arrival belongs to the decision batch. -/
theorem two_packets (retention : ℕ → ℝ) {firstTime deadline : ℕ} (a b : ℝ)
    (early : firstTime ≤ deadline) (atZero : retention 0 = 1) :
    packetMass (Finset.univ : Finset Bool) (fun late => if late then deadline else firstTime)
      (fun late => if late then b else a) retention deadline =
        Perception.PulseIntegration.drive (retention (deadline - firstTime)) a b := by
  simp [packetMass, Fintype.sum_bool, packetAt, early, atZero, Perception.PulseIntegration.drive]
  ring

/-- For a fixed passive prefix, assume the decision potential is affine in
the motor current with nonnegative coefficient `response`. After a loss
of retained input, a nondecreasing current capped at `cap` can still
reach the threshold exactly when the loss fits within the initial
threshold margin plus the available current reserve. -/
theorem current_reserve_iff {current cap response potential threshold loss : ℝ}
    (ordered : current ≤ cap) (response_nonneg : 0 ≤ response) :
    (∃ next ∈ Set.Icc current cap,
      threshold ≤ potential - loss + response * (next - current)) ↔
      loss ≤ potential - threshold + response * (cap - current) := by
  constructor
  · rintro ⟨next, bounds, fires⟩
    have gained := mul_le_mul_of_nonneg_left (sub_le_sub_right bounds.2 current) response_nonneg
    linarith
  · intro enough
    refine ⟨cap, ⟨ordered, le_rfl⟩, ?_⟩
    linarith

/-- At the current ceiling a cell has only its existing passive margin
available to absorb lost retained input. -/
theorem current_reserve_at_cap {cap response potential threshold loss : ℝ}
    (response_nonneg : 0 ≤ response) :
    (∃ next ∈ Set.Icc cap cap,
      threshold ≤ potential - loss + response * (next - cap)) ↔
      loss ≤ potential - threshold := by
  simpa using
    (current_reserve_iff (current := cap) (cap := cap) (potential := potential)
      (threshold := threshold) (loss := loss) le_rfl response_nonneg)

open scoped Classical in
/-- Moving the same two positive amplitudes between the two arrival
slots preserves charge and nonzero support count. Both first arrivals
are subthreshold. Only one ordering survives the same inhibition at
the second deadline. -/
theorem equal_charge_order_flip :
    let a : ℝ := 1 / 4
    let b : ℝ := 7 / 8
    let arrival : Bool → ℕ := fun late => if late then 1 else 0
    let r : ℕ → ℝ := fun age => if age = 0 then 1 else 1 / 2
    let x : Bool → ℝ := fun late => if late then b else a
    let y : Bool → ℝ := fun late => if late then a else b
    (∑ p, x p) = (∑ p, y p) ∧
      (Finset.univ.filter fun p => 0 < x p).card = 2 ∧
      (Finset.univ.filter fun p => 0 < y p).card = 2 ∧
      ¬ fires (15 / 16) 0 a 0 ∧ ¬ fires (15 / 16) 0 b 0 ∧
      fires (15 / 16) 0 (packetMass Finset.univ arrival x r 1) (1 / 16) ∧
      ¬ fires (15 / 16) 0 (packetMass Finset.univ arrival y r 1) (1 / 16) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Fintype.sum_bool]
  · have full : (Finset.univ.filter fun p : Bool => (0 : ℝ) < if p then 7/8 else 1/4) =
        Finset.univ := Finset.filter_eq_self.mpr (fun p _ => by cases p <;> norm_num)
    rw [full]
    decide
  · have full : (Finset.univ.filter fun p : Bool => (0 : ℝ) < if p then 1/4 else 7/8) =
        Finset.univ := Finset.filter_eq_self.mpr (fun p _ => by cases p <;> norm_num)
    rw [full]
    decide
  · norm_num [transfer_iff]
  · norm_num [transfer_iff]
  · rw [two_packets _ _ _ (by decide) (by simp)]
    norm_num [transfer_iff, Perception.PulseIntegration.drive]
  · rw [two_packets _ _ _ (by decide) (by simp)]
    norm_num [transfer_iff, Perception.PulseIntegration.drive]

end

end Research.ActionChoice.MotorInput
