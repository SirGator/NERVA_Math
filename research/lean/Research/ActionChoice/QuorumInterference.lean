module

public import Research.ActionChoice.MotorInput

@[expose] public section

/-! The margins are defined for a fixed test probe and fixed recipient sets.
They can be passive decision-batch margins, or maxima over a fixed eligible
window if each pointwise margin is known. The model assumes no endogenous
change in eligibility, packet timing, or other drive in the packet comparison. -/
namespace Research.ActionChoice.QuorumInterference

open MotorInput (packetAt packetMass)

noncomputable section

/-- A fixed packet list with nonnegative retention preserves the order of
delivered strengths in the integrated drive at the decision batch. -/
theorem packet_mass_monotone {Packet : Type*} (packets : Finset Packet)
    (arrival : Packet → ℕ) (retention : ℕ → ℝ) (deadline : ℕ)
    {old new : Packet → ℝ} (nonneg : ∀ age, 0 ≤ retention age)
    (more : ∀ p ∈ packets, old p ≤ new p) :
    packetMass packets arrival old retention deadline ≤
      packetMass packets arrival new retention deadline := by
  apply Finset.sum_le_sum
  intro p inPackets
  by_cases eligible : arrival p ≤ deadline
  · simpa [packetAt, eligible] using
      mul_le_mul_of_nonneg_left (more p inPackets) (nonneg (deadline - arrival p))
  · simp [packetAt, eligible]

open scoped Classical

def recruited {Cell : Type*} (group : Finset Cell) (margin : Cell → ℝ) : Finset Cell :=
  group.filter fun cell => 0 ≤ margin cell

def dual {Cell : Type*} (quota : ℕ) (left right : Finset Cell) (margin : Cell → ℝ) : Prop :=
  quota ≤ (recruited left margin).card ∧ quota ≤ (recruited right margin).card

theorem recruited_mono {Cell : Type*} (group : Finset Cell) {old new : Cell → ℝ}
    (more : ∀ cell ∈ group, old cell ≤ new cell) : recruited group old ⊆ recruited group new := by
  intro cell seen
  obtain ⟨inGroup, fired⟩ := Finset.mem_filter.mp seen
  exact Finset.mem_filter.mpr ⟨inGroup, fired.trans (more cell inGroup)⟩

/-- Coordinatewise nondecreasing support in both fixed groups leaves a dual
quorum in place, so an exclusive-quorum observer still abstains. -/
theorem dual_persists {Cell : Type*} [DecidableEq Cell] {quota : ℕ} {left right : Finset Cell}
    {old new : Cell → ℝ} (both : dual quota left right old)
    (more : ∀ cell ∈ left ∪ right, old cell ≤ new cell) : dual quota left right new := by
  constructor
  · exact both.1.trans (Finset.card_le_card (recruited_mono left
      fun cell member => more cell (Finset.mem_union.mpr (Or.inl member))))
  · exact both.2.trans (Finset.card_le_card (recruited_mono right
      fun cell member => more cell (Finset.mem_union.mpr (Or.inr member))))

/-- If the rival group falls below quota, this many previously recruited
members have to cross below threshold. New recruits cannot help the loss. -/
theorem quorum_loss_bound {Cell : Type*} [DecidableEq Cell] (group : Finset Cell) {quota : ℕ}
    {old new : Cell → ℝ} (loses : (recruited group new).card < quota) :
    (recruited group old).card + 1 - quota ≤
      (recruited group old \ recruited group new).card := by
  classical
  have size : (recruited group old).card ≤
      (recruited group old \ recruited group new).card + (recruited group new).card :=
    Finset.card_le_card_sdiff_add_card
  omega

/-- The crossing count is sufficient too when no new members are recruited. -/
theorem quorum_loss_iff_no_recruits {Cell : Type*} [DecidableEq Cell] (group : Finset Cell) {quota : ℕ}
    {old new : Cell → ℝ} (onlyLoss : recruited group new ⊆ recruited group old) :
    (recruited group new).card < quota ↔
      (recruited group old).card + 1 - quota ≤
        (recruited group old \ recruited group new).card := by
  classical
  have size := Finset.card_sdiff_add_card_eq_card onlyLoss
  omega

end

end Research.ActionChoice.QuorumInterference
