module

public import Research.LocalDynamics.TemporalAssociation

@[expose] public section

/-! A signed one-tick return path through a threshold relay with refractory state.
The recipient remains a linear membrane with no reset. -/
namespace Research.LocalDynamics.RelayFeedback

open TemporalAssociation IntrinsicSynapse

structure State where
  potential : ℝ
  relay : ℝ

/-- The relay fires when the recipient reaches threshold, except on the tick
immediately after a relay spike. -/
noncomputable def tick (leak threshold relayGain : ℝ) (previous : State)
    (contribution drive : ℝ) : State :=
  let v := membrane leak previous.potential contribution (drive + relayGain * previous.relay)
  ⟨v, if previous.relay = 0 ∧ threshold ≤ v then 1 else 0⟩

theorem relay_is_binary (leak threshold relayGain : ℝ) (previous : State)
    (contribution drive : ℝ) :
    (tick leak threshold relayGain previous contribution drive).relay = 0 ∨
    (tick leak threshold relayGain previous contribution drive).relay = 1 := by
  unfold tick
  dsimp only
  split_ifs <;> simp

/-- Local subtraction cancels the directly observed contribution and carry.
The separate return path survives in the residual. -/
theorem observation_eq_drive (leak threshold relayGain : ℝ) (current : State)
    (nextContribution nextDrive : ℝ) :
    observation leak current.potential
      (tick leak threshold relayGain current nextContribution nextDrive).potential
      nextContribution = nextDrive + relayGain * current.relay := by
  exact TemporalAssociation.observation_eq_drive _ _ _ _

/-- A direct input with the same amplitude can substitute for the relay return
while the output synapse of the relay is cut. -/
theorem replay_tick (leak threshold relayGain : ℝ) (previous : State)
    (contribution drive : ℝ) :
    tick leak threshold 0 previous contribution (drive + relayGain * previous.relay) =
      tick leak threshold relayGain previous contribution drive := by
  simp [tick]

/-- Every input pair carries the studied contact's contribution and the
external direct drive, in that order. -/
noncomputable def trace (leak threshold relayGain : ℝ) (start : State) :
    List (ℝ × ℝ) → List State
  | [] => []
  | (contribution, drive) :: remaining =>
    let next := tick leak threshold relayGain start contribution drive
    next :: trace leak threshold relayGain next remaining

/-- Record a replay stream while the relay path is active. The first
component of each input pair is preserved. -/
noncomputable def replayInputs (leak threshold relayGain : ℝ) (start : State) :
    List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (contribution, drive) :: remaining =>
    (contribution, drive + relayGain * start.relay) ::
      replayInputs leak threshold relayGain
        (tick leak threshold relayGain start contribution drive) remaining

/-- Passive membrane and contact observations cannot distinguish these two
finite histories, even with access to the entire membrane trace. -/
theorem replay_trace (leak threshold relayGain : ℝ) (start : State)
    (inputs : List (ℝ × ℝ)) :
    trace leak threshold 0 start (replayInputs leak threshold relayGain start inputs) =
      trace leak threshold relayGain start inputs := by
  induction inputs generalizing start with
  | nil => rfl
  | cons input remaining ih =>
    obtain ⟨contribution, drive⟩ := input
    rw [replayInputs, trace, trace, replay_tick, ih]

/-- A bounded additive input and decaying leak preserve a voltage bound
independently of the sign of the return path. Use the sum of magnitude
bounds for the contact, external drive and return path as the input bound. -/
theorem invariant {leak bound : ℝ} (leak_nonnegative : 0 ≤ leak)
    (threshold relayGain : ℝ) (start : State)
    (contribution drive : ℝ) (hstart : |start.potential| ≤ bound)
    (hdrive : |contribution| + |drive| + |relayGain * start.relay| ≤ (1 - leak) * bound) :
    |(tick leak threshold relayGain start contribution drive).potential| ≤ bound := by
  change |leak * start.potential + contribution + (drive + relayGain * start.relay)| ≤ bound
  calc
    _ ≤ |leak * start.potential + contribution| + |drive + relayGain * start.relay| :=
      abs_add_le _ _
    _ ≤ (|leak * start.potential| + |contribution|) + (|drive| + |relayGain * start.relay|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ bound := by
      rw [abs_mul, abs_of_nonneg leak_nonnegative]
      have hcarry := mul_le_mul_of_nonneg_left hstart leak_nonnegative
      linarith

/-- The experimental leak and amplitude caps give a voltage bound of 5/2
at every step from rest, regardless of cue/drive ordering. -/
theorem experimental_potential_bound {threshold relayGain : ℝ} {start : State}
    {contribution drive : ℝ} (hstart : |start.potential| ≤ 5 / 2)
    (hrelay : start.relay = 0 ∨ start.relay = 1) (hgain : |relayGain| ≤ 1 / 2)
    (hcontribution : |contribution| ≤ 7 / 8) (hdrive : |drive| ≤ 1 / 2) :
    |(tick (1 / 4) threshold relayGain start contribution drive).potential| ≤ 5 / 2 := by
  have hreturn : |relayGain * start.relay| ≤ 1 / 2 := by
    rcases hrelay with hzero | hone
    · norm_num [hzero]
    · simpa [hone] using hgain
  exact invariant (by norm_num) _ _ _ _ _ hstart (by linarith)

/-- An isolated cue evokes an echo when the return is open. The
positive evidence becomes negative when this return path is cut. -/
theorem echo_controls :
    let rest : State := ⟨0, 0⟩
    let cue := tick (1 / 4) (1 / 4) (1 / 2) rest (5 / 16) 0
    let echo := tick (1 / 4) (1 / 4) (1 / 2) cue 0 0
    let afterEcho := tick (1 / 4) (1 / 4) (1 / 2) echo 0 0
    let cut := tick (1 / 4) (1 / 4) 0 cue 0 0
    cue.relay = 1 ∧ echo.relay = 0 ∧ afterEcho.relay = 0 ∧
      sampleEvidence (1 / 4) rest.potential cue.potential echo.potential (5 / 16) 0 = 15 / 128 ∧
      sampleEvidence (1 / 4) rest.potential cue.potential cut.potential (5 / 16) 0 = -25 / 128 := by
  norm_num [tick, sampleEvidence, directionalEvidence_eq, innovation, observation, membrane]

/-- With the same direct pulse, the inhibitory return blocks threshold
crossing on its arrival tick. A pulse one tick later crosses threshold. -/
theorem inhibition_timing :
    let rest : State := ⟨0, 0⟩
    let cue := tick (1 / 4) (1 / 4) 0 rest (5 / 16) 0
    let openPulse := tick (1 / 4) (1 / 4) 0 cue 0 (1 / 2)
    let inhibitedPulse := tick (1 / 4) (1 / 4) (-1 / 2) cue 0 (1 / 2)
    let inhibitedSilence := tick (1 / 4) (1 / 4) (-1 / 2) cue 0 0
    let delayedPulse := tick (1 / 4) (1 / 4) (-1 / 2) inhibitedSilence 0 (1 / 2)
    3 / 8 ≤ openPulse.potential ∧ inhibitedPulse.potential < 3 / 8 ∧
      3 / 8 ≤ delayedPulse.potential := by
  norm_num [tick, membrane]

/-- The excitatory return lets a smaller direct input cross the same
readout threshold. -/
theorem excitation_enables :
    let rest : State := ⟨0, 0⟩
    let cue := tick (1 / 4) (1 / 4) 0 rest (5 / 16) 0
    let cutPulse := tick (1 / 4) (1 / 4) 0 cue 0 (1 / 4)
    let excitedPulse := tick (1 / 4) (1 / 4) (1 / 2) cue 0 (1 / 4)
    cutPulse.potential < 3 / 8 ∧ 3 / 8 ≤ excitedPulse.potential := by
  norm_num [tick, membrane]

end Research.LocalDynamics.RelayFeedback
