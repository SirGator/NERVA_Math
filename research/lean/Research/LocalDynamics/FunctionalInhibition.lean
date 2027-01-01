module

public import Research.LocalDynamics.ExternalValidation

@[expose] public section

namespace Research.LocalDynamics.FunctionalInhibition

open ExternalValidation (indicator)

/-- A readout receives the full own signal and half the competing signal. -/
noncomputable def raw (background own competing : ℝ) : ℝ :=
  background + own + competing / 2

noncomputable def localVoltage (background own competing : ℝ) : ℝ :=
  raw background own competing - (background + competing / 2)

noncomputable def fires (potential : ℝ) : Bool :=
  decide (1 ≤ potential)

theorem local_cancels_interference (background own competing : ℝ) :
    localVoltage background own competing = own := by
  unfold localVoltage raw
  ring

@[simp] theorem fires_indicator (signal : Bool) : fires (indicator signal) = signal := by
  cases signal <;> norm_num [indicator, fires]

noncomputable def localOutput (background : ℝ) (signalA signalB : Bool) : Bool × Bool :=
  (fires (localVoltage background (indicator signalA) (indicator signalB)),
    fires (localVoltage background (indicator signalB) (indicator signalA)))

noncomputable def uniformOutput (background : ℝ) (signalA signalB : Bool) : Bool × Bool :=
  (fires (raw background (indicator signalA) (indicator signalB) - 1 / 2),
    fires (raw background (indicator signalB) (indicator signalA) - 1 / 2))

theorem local_recovers_mask (background : ℝ) (signalA signalB : Bool) :
    localOutput background signalA signalB = (signalA, signalB) := by
  simp [localOutput, local_cancels_interference]

/-- At the two tested backgrounds, uniform inhibition loses singleton
masks in opposite ways. It suppresses them at low background and
merges them at high background. -/
theorem uniform_low_background (signalA signalB : Bool) :
    uniformOutput 0 signalA signalB = (signalA && signalB, signalA && signalB) := by
  cases signalA <;> cases signalB <;> norm_num [uniformOutput, raw, indicator, fires]

theorem uniform_high_background (signalA signalB : Bool) :
    uniformOutput (5 / 4) signalA signalB = (signalA || signalB, signalA || signalB) := by
  cases signalA <;> cases signalB <;> norm_num [uniformOutput, raw, indicator, fires]

structure Trial where
  background : ℝ
  signalA : Bool
  signalB : Bool

noncomputable def balancedTrials : List Trial :=
  [⟨0, false, false⟩, ⟨0, true, false⟩, ⟨0, false, true⟩, ⟨0, true, true⟩,
    ⟨5 / 4, false, false⟩, ⟨5 / 4, true, false⟩, ⟨5 / 4, false, true⟩, ⟨5 / 4, true, true⟩]

def spikeCount (mask : Bool × Bool) : ℕ :=
  mask.1.toNat + mask.2.toNat

noncomputable def totalSpikes (output : ℝ → Bool → Bool → Bool × Bool) : ℕ :=
  (balancedTrials.map (fun t => spikeCount (output t.background t.signalA t.signalB))).sum

noncomputable def exactMasks (output : ℝ → Bool → Bool → Bool × Bool) : ℕ :=
  (balancedTrials.map
    (fun t => if output t.background t.signalA t.signalB = (t.signalA, t.signalB)
      then 1 else 0)).sum

theorem same_total_spikes :
    totalSpikes localOutput = 8 ∧ totalSpikes uniformOutput = 8 := by
  constructor <;> simp [totalSpikes, balancedTrials, local_recovers_mask,
    uniform_low_background, uniform_high_background, spikeCount, Bool.toNat]

theorem different_exact_masks :
    exactMasks localOutput = 8 ∧ exactMasks uniformOutput = 4 := by
  constructor <;> simp [exactMasks, balancedTrials, local_recovers_mask,
    uniform_low_background, uniform_high_background]

/-- Even an arbitrary fixed offset cannot keep the low-background own pulse
and suppress the higher competing-only pulse at the same threshold. -/
theorem fixed_offset_cannot_separate (offset : ℝ) :
    ¬ (fires (raw 0 1 0 - offset) = true ∧
       fires (raw (5 / 4) 0 1 - offset) = false) := by
  intro h
  obtain ⟨own, competing⟩ := h
  have ho : 1 ≤ raw 0 1 0 - offset := of_decide_eq_true own
  have hc : ¬ 1 ≤ raw (5 / 4) 0 1 - offset := of_decide_eq_false competing
  unfold raw at ho hc
  linarith [lt_of_not_ge hc]

end Research.LocalDynamics.FunctionalInhibition
