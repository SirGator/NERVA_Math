module

public import Research.LocalDynamics.IntrinsicSynapse

@[expose] public section

/-! A presynaptic pulse predicts a direct postsynaptic drive one tick later.
The postsynaptic cell is linear and has no reset in this experiment. -/
namespace Research.LocalDynamics.TemporalAssociation

open IntrinsicSynapse

/-- Membrane transition with a known leak and two additive inputs. -/
def membrane (leak previous contribution drive : ℝ) : ℝ :=
  leak * previous + contribution + drive

def innovation (leak previous current : ℝ) : ℝ :=
  current - leak * previous

/-- Remove the known carry and the new contribution of this contact
from the following membrane sample. -/
def observation (leak current next nextContribution : ℝ) : ℝ :=
  innovation leak current next - nextContribution

theorem innovation_eq (leak previous contribution drive : ℝ) :
    innovation leak previous (membrane leak previous contribution drive) =
      contribution + drive := by
  unfold innovation membrane
  ring

theorem observation_eq_drive (leak current nextContribution nextDrive : ℝ) :
    observation leak current (membrane leak current nextContribution nextDrive)
      nextContribution = nextDrive := by
  unfold observation
  rw [innovation_eq, add_sub_cancel_left]

/-- The learner uses membrane samples and contact contributions at two
consecutive ticks. The direct drive is absent from the learning interface. -/
noncomputable def sampleEvidence (leak previous current next contribution nextContribution : ℝ) :
    ℝ :=
  directionalEvidence (innovation leak previous current) contribution
    (observation leak current next nextContribution)

theorem sample_evidence_eq (leak previous contribution drive nextContribution nextDrive : ℝ) :
    let current := membrane leak previous contribution drive
    sampleEvidence leak previous current (membrane leak current nextContribution nextDrive)
      contribution nextContribution = 2 * contribution * (nextDrive - (contribution + drive)) := by
  dsimp only
  rw [sampleEvidence, directionalEvidence_eq, innovation_eq, observation_eq_drive]

theorem inactive_evidence (leak previous current next nextContribution : ℝ) :
    sampleEvidence leak previous current next 0 nextContribution = 0 := by
  simp [sampleEvidence, directionalEvidence_eq]

/-- With zero current and future direct drive, the old pulse cannot obtain
positive evidence from either residual membrane charge or its next pulse. -/
theorem no_self_credit (leak previous contribution nextContribution : ℝ) :
    let current := membrane leak previous contribution 0
    sampleEvidence leak previous current (membrane leak current nextContribution 0)
      contribution nextContribution = -2 * contribution ^ 2 := by
  dsimp only
  rw [sample_evidence_eq]
  ring

/-- Using the following raw potential rewards a repeated positive pulse
even without any direct drive. Removing carry and the new pulse reverses
that sign. -/
theorem burst_control {leak contribution : ℝ} (hl : 0 < leak) (hc : 0 < contribution) :
    0 < directionalEvidence contribution contribution
      (membrane leak contribution contribution 0) ∧
    sampleEvidence leak 0 (membrane leak 0 contribution 0)
      (membrane leak (membrane leak 0 contribution 0) contribution 0)
      contribution contribution < 0 := by
  constructor
  · rw [directionalEvidence_eq]
    unfold membrane
    have hg : 0 < leak * contribution := mul_pos hl hc
    exact mul_pos (by positivity) (by linarith)
  · rw [no_self_credit]
    have hg : 0 < contribution ^ 2 := pow_pos hc 2
    linarith

/-- A nonzero minimum strength permits evidence even at the normalized
weight lower bound. -/
noncomputable def strength (w : ℝ) : ℝ := 1 / 8 + 3 / 4 * w

theorem strength_bounds {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    strength w ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
  unfold strength
  have hlo := hw.1
  have hhi := hw.2
  exact ⟨by linarith, by linarith⟩

/-- With a fraction `duty` of active ticks, all having zero current drive
and the same next drive, inactive ticks contribute zero to the mean. -/
noncomputable def meanEvidence (w duty nextDrive : ℝ) : ℝ :=
  duty * (2 * strength w * (nextDrive - strength w))

/-- The window observes four membrane samples with the only presynaptic
pulse in tick zero. The two inactive scores vanish, so subsequent
direct drives affect neither the mean nor the weight update. -/
theorem one_pulse_window (leak previous w firstDrive secondDrive thirdDrive : ℝ) :
    let c := strength w
    let v₀ := membrane leak previous c 0
    let v₁ := membrane leak v₀ 0 firstDrive
    let v₂ := membrane leak v₁ 0 secondDrive
    let v₃ := membrane leak v₂ 0 thirdDrive
    (sampleEvidence leak previous v₀ v₁ c 0 +
      sampleEvidence leak v₀ v₁ v₂ 0 0 +
      sampleEvidence leak v₁ v₂ v₃ 0 0) / 3 = meanEvidence w (1 / 3) firstDrive := by
  dsimp only
  rw [inactive_evidence, inactive_evidence, sample_evidence_eq]
  unfold meanEvidence
  ring

theorem matched_mean_eq (w duty : ℝ) :
    meanEvidence w duty (1 / 2) = (duty * (3 / 2) * strength w) * (1 / 2 - w) := by
  unfold meanEvidence strength
  ring

theorem shifted_mean_negative {w duty : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 < duty) : meanEvidence w duty 0 < 0 := by
  have hs : 0 < strength w := lt_of_lt_of_le (by norm_num) (strength_bounds hw).1
  unfold meanEvidence
  exact mul_neg_of_pos_of_neg hd (mul_neg_of_pos_of_neg (by positivity) (by linarith))

theorem shifted_weakens {w duty gain : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hwpos : 0 < w) (hd : 0 < duty) (hg : 0 < gain) :
    step w (meanEvidence w duty 0) gain < w :=
  weakens hwpos (shifted_mean_negative hw hd) hg

theorem matched_fixed_point (duty gain : ℝ) :
    step (1 / 2) (meanEvidence (1 / 2) duty (1 / 2)) gain = 1 / 2 := by
  rw [matched_mean_eq]
  simp [neutral]

theorem matched_strengthens {w duty gain : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hleft : w < 1 / 2) (hd : 0 < duty) (hg : 0 < gain) :
    w < step w (meanEvidence w duty (1 / 2)) gain := by
  have hs : 0 < strength w := lt_of_lt_of_le (by norm_num) (strength_bounds hw).1
  rw [matched_mean_eq]
  exact strengthens (by linarith) (mul_pos (by positivity) (sub_pos.mpr hleft)) hg

theorem matched_weakens {w duty gain : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hright : 1 / 2 < w) (hd : 0 < duty) (hg : 0 < gain) :
    step w (meanEvidence w duty (1 / 2)) gain < w := by
  have hs : 0 < strength w := lt_of_lt_of_le (by norm_num) (strength_bounds hw).1
  rw [matched_mean_eq]
  exact weakens (by linarith) (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hright)) hg

/-- In a matched window with one pulse among three scored transitions and
gain 1/4, the signed distance to the equilibrium is multiplied by a positive
factor below one. This yields monotone convergence without overshoot. -/
theorem matched_window_contraction {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ∃ factor ∈ Set.Icc (57 / 64 : ℝ) (127 / 128),
      step w (meanEvidence w (1 / 3) (1 / 2)) (1 / 4) - 1 / 2 =
        factor * (w - 1 / 2) := by
  have hw₀ := hw.1
  have hw₁ := hw.2
  have hs₀ := (strength_bounds hw).1
  have hs₁ := (strength_bounds hw).2
  have hs : 0 < strength w := by linarith
  have hmean : meanEvidence w (1 / 3) (1 / 2) = strength w / 2 * (1 / 2 - w) := by
    rw [matched_mean_eq]
    ring
  have habs : |meanEvidence w (1 / 3) (1 / 2)| ≤ 1 := by
    rw [hmean, abs_mul, abs_of_nonneg (by positivity : 0 ≤ strength w / 2)]
    have hgap : |1 / 2 - w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ ≤ (7 / 8 / 2) * (1 / 2) :=
        mul_le_mul (by linarith) hgap (abs_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  let distance := if w < 1 / 2 then 1 - w else w
  have hd : distance ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    dsimp [distance]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  refine ⟨1 - strength w * distance / 8, ⟨?_, ?_⟩, ?_⟩
  · have h := mul_le_mul hs₁ hd.2 (by linarith [hd.1]) (by norm_num : (0 : ℝ) ≤ 7 / 8)
    linarith
  · have h := mul_le_mul hs₀ hd.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) hs.le
    linarith
  unfold step rate
  rw [min_eq_right habs, hmean]
  by_cases hlt : w < 1 / 2
  · have hm : 0 < strength w / 2 * (1 / 2 - w) := mul_pos (by positivity) (sub_pos.mpr hlt)
    simp only [distance, ite_eq_left hlt, ite_eq_left hm, abs_of_pos hm]
    ring
  · have hm : strength w / 2 * (1 / 2 - w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt hlt))
    simp only [distance, ite_eq_right hlt, ite_eq_right (not_lt.mpr hm), abs_of_nonpos hm]
    ring

/-- The same pulse without a following drive converges toward the lower
weight bound. The minimum strength keeps the contraction uniformly strict. -/
theorem shifted_window_contraction {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ∃ factor ∈ Set.Icc (335 / 384 : ℝ) (383 / 384),
      step w (meanEvidence w (1 / 3) 0) (1 / 4) = factor * w := by
  have hs₀ := (strength_bounds hw).1
  have hs₁ := (strength_bounds hw).2
  have hs : 0 ≤ strength w := by linarith
  have hs_sq₀ : (1 / 8 : ℝ) ^ 2 ≤ strength w ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hs₀ 2
  have hs_sq₁ : strength w ^ 2 ≤ (7 / 8 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hs hs₁ 2
  have he : meanEvidence w (1 / 3) 0 = -(2 / 3) * strength w ^ 2 := by
    unfold meanEvidence
    ring
  have hm := shifted_mean_negative hw (by norm_num : (0 : ℝ) < 1 / 3)
  have habs : |meanEvidence w (1 / 3) 0| ≤ 1 := by
    rw [abs_of_neg hm, he]
    linarith
  refine ⟨1 - strength w ^ 2 / 6, ⟨by linarith, by linarith⟩, ?_⟩
  unfold step rate
  rw [min_eq_right habs, abs_of_neg hm, ite_eq_right (not_lt.mpr hm.le), he]
  ring

theorem frozen_weight (w mean : ℝ) : step w mean 0 = w := by
  simp [step, rate]

end Research.LocalDynamics.TemporalAssociation
