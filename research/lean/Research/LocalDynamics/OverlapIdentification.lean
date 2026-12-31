module

public import Research.LocalDynamics.RelayFeedback

@[expose] public section

/-! Identification of four additive source gains from six overlapping cues. -/
namespace Research.LocalDynamics.OverlapIdentification

/-- Each observation activates exactly two of the four sources.
Here the arguments are the errors in their four gains. -/
noncomputable def pairLoss (d₀ d₁ d₂ d₃ : ℝ) : ℝ :=
  (d₀ + d₁) ^ 2 + (d₀ + d₂) ^ 2 + (d₀ + d₃) ^ 2 +
    (d₁ + d₂) ^ 2 + (d₁ + d₃) ^ 2 + (d₂ + d₃) ^ 2

theorem pair_loss_eq (d₀ d₁ d₂ d₃ : ℝ) :
    pairLoss d₀ d₁ d₂ d₃ =
      2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) + (d₀ + d₁ + d₂ + d₃) ^ 2 := by
  unfold pairLoss
  ring

/-- Even with no isolated cue, the pair residuals bound the squared gain error. -/
theorem gain_error_bound (d₀ d₁ d₂ d₃ : ℝ) :
    2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) ≤ pairLoss d₀ d₁ d₂ d₃ := by
  rw [pair_loss_eq]
  linarith [sq_nonneg (d₀ + d₁ + d₂ + d₃)]

theorem pair_loss_upper_bound (d₀ d₁ d₂ d₃ : ℝ) :
    pairLoss d₀ d₁ d₂ d₃ ≤ 6 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) := by
  have hdiff :
      6 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) = pairLoss d₀ d₁ d₂ d₃ +
        (d₀ - d₁) ^ 2 + (d₀ - d₂) ^ 2 + (d₀ - d₃) ^ 2 +
        (d₁ - d₂) ^ 2 + (d₁ - d₃) ^ 2 + (d₂ - d₃) ^ 2 := by
    unfold pairLoss
    ring
  linarith only [hdiff, sq_nonneg (d₀ - d₁), sq_nonneg (d₀ - d₂), sq_nonneg (d₀ - d₃),
    sq_nonneg (d₁ - d₂), sq_nonneg (d₁ - d₃), sq_nonneg (d₂ - d₃)]

/-- Two gains agreeing on all six pairs have zero difference at every source. -/
theorem gains_identified {d₀ d₁ d₂ d₃ : ℝ} (h : pairLoss d₀ d₁ d₂ d₃ = 0) :
    d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 := by
  have hb := gain_error_bound d₀ d₁ d₂ d₃
  rw [h] at hb
  have h₀ : d₀ ^ 2 = 0 := by linarith [sq_nonneg d₀, sq_nonneg d₁, sq_nonneg d₂, sq_nonneg d₃]
  have h₁ : d₁ ^ 2 = 0 := by linarith [sq_nonneg d₀, sq_nonneg d₁, sq_nonneg d₂, sq_nonneg d₃]
  have h₂ : d₂ ^ 2 = 0 := by linarith [sq_nonneg d₀, sq_nonneg d₁, sq_nonneg d₂, sq_nonneg d₃]
  have h₃ : d₃ ^ 2 = 0 := by linarith [sq_nonneg d₀, sq_nonneg d₁, sq_nonneg d₂, sq_nonneg d₃]
  exact ⟨by simpa [pow_two] using h₀, by simpa [pow_two] using h₁,
    by simpa [pow_two] using h₂, by simpa [pow_two] using h₃⟩

noncomputable def response (g₀ g₁ g₂ g₃ x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  g₀ * x₀ + g₁ * x₁ + g₂ * x₂ + g₃ * x₃

/-- The pair-fit loss also controls the prediction error on a novel additive
mixture, with the squared magnitude of its inputs as the scale factor. -/
theorem mixture_error_bound (d₀ d₁ d₂ d₃ x₀ x₁ x₂ x₃ : ℝ) :
    2 * response d₀ d₁ d₂ d₃ x₀ x₁ x₂ x₃ ^ 2 ≤
      pairLoss d₀ d₁ d₂ d₃ * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := by
  have hnorm : 0 ≤ x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 :=
    add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hgram :
      (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) =
        response d₀ d₁ d₂ d₃ x₀ x₁ x₂ x₃ ^ 2 +
          (d₀ * x₁ - d₁ * x₀) ^ 2 + (d₀ * x₂ - d₂ * x₀) ^ 2 + (d₀ * x₃ - d₃ * x₀) ^ 2 +
          (d₁ * x₂ - d₂ * x₁) ^ 2 + (d₁ * x₃ - d₃ * x₁) ^ 2 +
          (d₂ * x₃ - d₃ * x₂) ^ 2 := by
    unfold response
    ring
  have hcs : response d₀ d₁ d₂ d₃ x₀ x₁ x₂ x₃ ^ 2 ≤
      (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := by
    linarith only [hgram, sq_nonneg (d₀ * x₁ - d₁ * x₀), sq_nonneg (d₀ * x₂ - d₂ * x₀),
      sq_nonneg (d₀ * x₃ - d₃ * x₀), sq_nonneg (d₁ * x₂ - d₂ * x₁),
      sq_nonneg (d₁ * x₃ - d₃ * x₁), sq_nonneg (d₂ * x₃ - d₃ * x₂)]
  calc
    _ ≤ 2 * ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) *
        (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2)) := mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = (2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2)) *
        (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (gain_error_bound _ _ _ _) hnorm

/-- If the first two sources always share the same activity, transferring
gain between them leaves every additive observation invariant. -/
theorem coupled_sources (g₀ g₁ g₂ g₃ transfer x x₂ x₃ : ℝ) :
    response (g₀ + transfer) (g₁ - transfer) g₂ g₃ x x x₂ x₃ =
      response g₀ g₁ g₂ g₃ x x x₂ x₃ := by
  unfold response
  ring

/-- A probe that breaks the coupling detects the gain transfer whenever
the source activations differ and the transfer is nonzero. -/
theorem uncoupled_probe {g₀ g₁ g₂ g₃ transfer x₀ x₁ x₂ x₃ : ℝ}
    (ht : transfer ≠ 0) (hx : x₀ ≠ x₁) :
    response (g₀ + transfer) (g₁ - transfer) g₂ g₃ x₀ x₁ x₂ x₃ ≠
      response g₀ g₁ g₂ g₃ x₀ x₁ x₂ x₃ := by
  intro h
  have hz : transfer * (x₀ - x₁) = 0 := by
    unfold response at h
    linarith only [h, show transfer * (x₀ - x₁) =
      (g₀ + transfer) * x₀ + (g₁ - transfer) * x₁ - (g₀ * x₀ + g₁ * x₁) by ring]
  exact (mul_ne_zero ht (sub_ne_zero.mpr hx)) hz

/-- A fixed return on every training pair can be fitted by
shifting all gains, producing a bias proportional to the active inputs. -/
theorem common_gain_shift (g₀ g₁ g₂ g₃ returnDrive x₀ x₁ x₂ x₃ : ℝ) :
    response (g₀ + returnDrive / 2) (g₁ + returnDrive / 2)
        (g₂ + returnDrive / 2) (g₃ + returnDrive / 2) x₀ x₁ x₂ x₃ =
      response g₀ g₁ g₂ g₃ x₀ x₁ x₂ x₃ + returnDrive / 2 * (x₀ + x₁ + x₂ + x₃) := by
  unfold response
  ring

theorem common_return_on_pairs (g₀ g₁ g₂ g₃ returnDrive x₀ x₁ x₂ x₃ : ℝ)
    (hpair : x₀ + x₁ + x₂ + x₃ = 2) :
    response (g₀ + returnDrive / 2) (g₁ + returnDrive / 2)
        (g₂ + returnDrive / 2) (g₃ + returnDrive / 2) x₀ x₁ x₂ x₃ =
      response g₀ g₁ g₂ g₃ x₀ x₁ x₂ x₃ + returnDrive := by
  rw [common_gain_shift, hpair, div_mul_cancel₀ _ (by norm_num)]

/-- Cutting the relay gives a local observation of the external next drive.
The contribution subtracted here may be the sum of all active contacts. -/
theorem cut_reference_recovers_drive (leak threshold : ℝ) (current : RelayFeedback.State)
    (nextContribution nextDrive : ℝ) :
    TemporalAssociation.observation leak current.potential
      (RelayFeedback.tick leak threshold 0 current nextContribution nextDrive).potential
      nextContribution = nextDrive := by
  simpa only [zero_mul, add_zero] using
    RelayFeedback.observation_eq_drive leak threshold 0 current nextContribution nextDrive

end Research.LocalDynamics.OverlapIdentification
