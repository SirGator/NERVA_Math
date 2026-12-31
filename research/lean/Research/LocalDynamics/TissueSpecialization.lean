module

public import Research.LocalDynamics.OverlapIdentification

@[expose] public section

/-! Two locally selected time windows can give different targets for the same
four cues. The six overlapping pairs determine the gains in each window. -/
namespace Research.LocalDynamics.TissueSpecialization

open OverlapIdentification

abbrev Gains := Fin 4 → ℝ

/-- Summed squared prediction error over the six pairs of distinct cues. -/
noncomputable def loss (estimate target : Gains) : ℝ :=
  pairLoss (estimate 0 - target 0) (estimate 1 - target 1)
    (estimate 2 - target 2) (estimate 3 - target 3)

theorem loss_nonneg (estimate target : Gains) : 0 ≤ loss estimate target := by
  unfold loss pairLoss
  positivity

theorem loss_zero_iff (estimate target : Gains) :
    loss estimate target = 0 ↔ estimate = target := by
  constructor
  · intro h
    obtain ⟨h₀, h₁, h₂, h₃⟩ := gains_identified h
    funext cue
    fin_cases cue
    · exact sub_eq_zero.mp h₀
    · exact sub_eq_zero.mp h₁
    · exact sub_eq_zero.mp h₂
    · exact sub_eq_zero.mp h₃
  · rintro rfl
    simp [loss, pairLoss]

noncomputable def midpointGains (fast slow : Gains) : Gains :=
  fun cue => (fast cue + slow cue) / 2

/-- The irreducible loss of a shared estimate is half the pair loss between
the two time windows. The remaining error is distance from their mean. -/
theorem shared_loss_decomposition (estimate fast slow : Gains) :
    loss estimate fast + loss estimate slow =
      2 * loss estimate (midpointGains fast slow) + loss fast slow / 2 := by
  unfold loss midpointGains pairLoss
  ring

theorem shared_loss_floor (estimate fast slow : Gains) :
    loss fast slow / 2 ≤ loss estimate fast + loss estimate slow := by
  rw [shared_loss_decomposition]
  linarith only [loss_nonneg estimate (midpointGains fast slow)]

/-- A shared estimate minimizes the combined error exactly at the midpoint. -/
theorem shared_attains_floor_iff (estimate fast slow : Gains) :
    loss estimate fast + loss estimate slow = loss fast slow / 2 ↔
      estimate = midpointGains fast slow := by
  rw [shared_loss_decomposition, ← loss_zero_iff estimate (midpointGains fast slow)]
  constructor <;> intro h <;> linarith only [h]

theorem shared_loss_pos_of_distinct (estimate fast slow : Gains) (h : fast ≠ slow) :
    0 < loss estimate fast + loss estimate slow := by
  have hpos : 0 < loss fast slow := lt_of_le_of_ne (loss_nonneg fast slow)
    (Ne.symm (fun heq => h ((loss_zero_iff fast slow).mp heq)))
  linarith only [hpos, shared_loss_floor estimate fast slow]

/-- Independently fitted gains are assigned by the observed windows.
Exchanging the targets therefore exchanges the unique zero-loss assignment. -/
theorem separate_loss_zero_iff (first second fast slow : Gains) :
    loss first fast + loss second slow = 0 ↔ first = fast ∧ second = slow := by
  constructor
  · intro h
    have h₁ := loss_nonneg first fast
    have h₂ := loss_nonneg second slow
    exact ⟨(loss_zero_iff first fast).mp (by linarith only [h, h₁, h₂]),
      (loss_zero_iff second slow).mp (by linarith only [h, h₁, h₂])⟩
  · rintro ⟨rfl, rfl⟩
    simp [loss, pairLoss]

theorem window_swap (first second fast slow : Gains)
    (fit : loss first fast + loss second slow = 0) :
    loss second fast + loss first slow = 0 ↔ fast = slow := by
  obtain ⟨rfl, rfl⟩ := (separate_loss_zero_iff first second fast slow).mp fit
  rw [separate_loss_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

/-- A change at one role affects exactly the three pairs containing it. -/
theorem single_role_gap (base : Gains) (role : Fin 4) (gap : ℝ) :
    loss (fun cue => base cue + if cue = role then gap else 0) base = 3 * gap ^ 2 := by
  fin_cases role <;> (simp [loss, pairLoss]; ring)

theorem single_role_shared_floor (estimate base : Gains) (role : Fin 4) (gap : ℝ) :
    3 * gap ^ 2 / 2 ≤
      loss estimate (fun cue => base cue + if cue = role then gap else 0) +
        loss estimate base := by
  have h := shared_loss_floor estimate
    (fun cue => base cue + if cue = role then gap else 0) base
  rw [single_role_gap] at h
  linarith only [h]

/-- A one-tick cut recovers the drive at the selected sample. Earlier membrane
charge, including charge caused by a different time window, may be arbitrary. -/
theorem sample_at_window_after_unsilenced_tick (leak threshold relayGain : ℝ)
    (start : RelayFeedback.State) (earlyContribution earlyDrive lateContribution lateDrive : ℝ) :
    let prior := RelayFeedback.tick leak threshold relayGain start earlyContribution earlyDrive
    let sample := RelayFeedback.tick leak threshold 0 prior lateContribution lateDrive
    TemporalAssociation.observation leak prior.potential sample.potential lateContribution =
      lateDrive := by
  exact cut_reference_recovers_drive leak threshold _ lateContribution lateDrive

end Research.LocalDynamics.TissueSpecialization
