module

public import Research.LocalDynamics.IntrinsicSynapse

@[expose] public section

namespace Research.LocalDynamics.FixedTraceLearning

open scoped BigOperators

/-- The selected contact is the only term that changes on a fixed trace.
Its polarity `s` is held fixed across the observed arrivals. -/
noncomputable def impliedGain (s background reference : ℝ) : ℝ :=
  s * (reference - background)

theorem signed_loss (s background reference gain : ℝ) (hs : s ^ 2 = 1) :
    (reference - (background + s * gain)) ^ 2 =
      (impliedGain s background reference - gain) ^ 2 := by
  calc
    _ = (s * (reference - (background + s * gain))) ^ 2 := by
      rw [mul_pow, hs, one_mul]
    _ = _ := by
      congr 1
      unfold impliedGain
      nlinarith only [congrArg (fun x : ℝ => x * gain) hs]

noncomputable def meanGain {ι : Type*} (batch : Finset ι) (target : ι → ℝ) : ℝ :=
  (∑ i ∈ batch, target i) / (batch.card : ℝ)

noncomputable def batchLoss {ι : Type*} (batch : Finset ι) (target : ι → ℝ) (gain : ℝ) : ℝ :=
  ∑ i ∈ batch, (target i - gain) ^ 2

/-- The mean determines every gain comparison on one fixed nonempty batch. -/
theorem batch_loss_decomposition {ι : Type*} {batch : Finset ι}
    (hb : batch.Nonempty) (target : ι → ℝ) (gain : ℝ) :
    batchLoss batch target gain =
      batchLoss batch target (meanGain batch target) +
        (batch.card : ℝ) * (gain - meanGain batch target) ^ 2 := by
  let μ := meanGain batch target
  have hn : (batch.card : ℝ) ≠ 0 := by
    exact_mod_cast hb.card_pos.ne'
  have hsum : (∑ i ∈ batch, (target i - μ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold μ meanGain
    rw [mul_div_cancel₀ _ hn]
    exact sub_self _
  change batchLoss batch target gain =
    batchLoss batch target μ + (batch.card : ℝ) * (gain - μ) ^ 2
  unfold batchLoss
  calc
    _ = ∑ i ∈ batch, ((target i - μ) ^ 2 + (gain - μ) ^ 2 -
          (2 * (gain - μ)) * (target i - μ)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
        mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]

/-- Projection to the H275 magnitude interval. -/
noncomputable def clipGain (gain : ℝ) : ℝ :=
  min 2 (max 0 gain)

theorem clip_gain_bounds (estimate : ℝ) : clipGain estimate ∈ Set.Icc (0 : ℝ) 2 := by
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem clip_gain_closest {gain mean : ℝ} (hg : gain ∈ Set.Icc (0 : ℝ) 2) :
    (clipGain mean - mean) ^ 2 ≤ (gain - mean) ^ 2 := by
  rcases hg with ⟨hg₀, hg₂⟩
  by_cases h₀ : mean ≤ 0
  · rw [clipGain, max_eq_left h₀, min_eq_right (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [mul_nonneg hg₀ (show 0 ≤ gain - 2 * mean by linarith)]
  rw [clipGain, max_eq_right (le_of_not_ge h₀)]
  by_cases h₂ : mean ≤ 2
  · rw [min_eq_right h₂]
    simpa using sq_nonneg (gain - mean)
  · rw [min_eq_left (le_of_not_ge h₂)]
    have hmean : 2 ≤ mean := le_of_not_ge h₂
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg₂)
      (show 0 ≤ 2 * mean - gain - 2 by linarith)]

theorem clipped_mean_minimizes {ι : Type*} {batch : Finset ι} (hb : batch.Nonempty)
    (target : ι → ℝ) {gain : ℝ} (hg : gain ∈ Set.Icc (0 : ℝ) 2) :
    batchLoss batch target (clipGain (meanGain batch target)) ≤ batchLoss batch target gain := by
  rw [batch_loss_decomposition hb, batch_loss_decomposition hb target gain]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (clip_gain_closest hg)
    (Nat.cast_nonneg _))

/-- A signed arrival has directional gain evidence proportional to
its distance from the gain implied by that sample. -/
theorem signed_evidence (s background reference gain : ℝ) (hs : s ^ 2 = 1) :
    IntrinsicSynapse.directionalEvidence (background + s * gain) (s * gain) reference =
      2 * gain * (impliedGain s background reference - gain) := by
  rw [IntrinsicSynapse.directionalEvidence_eq]
  unfold impliedGain
  nlinarith only [congrArg (fun x : ℝ => 2 * gain ^ 2 * x) hs]

theorem mean_signed_evidence {ι : Type*} {batch : Finset ι} (hb : batch.Nonempty)
    (s gain : ℝ) (background reference : ι → ℝ) (hs : s ^ 2 = 1) :
    (∑ i ∈ batch, IntrinsicSynapse.directionalEvidence
      (background i + s * gain) (s * gain) (reference i)) / (batch.card : ℝ) =
      2 * gain * (meanGain batch (fun i => impliedGain s (background i) (reference i)) - gain) := by
  simp_rw [signed_evidence _ _ _ _ hs]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hn : (batch.card : ℝ) ≠ 0 := by
    exact_mod_cast hb.card_pos.ne'
  unfold meanGain
  field_simp [hn]

/-- At gain rate 1/4, one E9 step cannot increase squared deviation
from the implied mean of the same frozen batch on H275's interval. -/
theorem step_squared_deviation {gain mean : ℝ} (hg : gain ∈ Set.Icc (0 : ℝ) 2) :
    (2 * IntrinsicSynapse.step (gain / 2) (2 * gain * (mean - gain)) (1 / 4) - mean) ^ 2 ≤
      (gain - mean) ^ 2 := by
  let e := 2 * gain * (mean - gain)
  let a := min 1 |e|
  let updated := 2 * IntrinsicSynapse.step (gain / 2) e (1 / 4)
  change (updated - mean) ^ 2 ≤ (gain - mean) ^ 2
  have hg₀ : 0 ≤ gain := hg.1
  have hg₂ : gain ≤ 2 := hg.2
  have ha₀ : 0 ≤ a := le_min zero_le_one (abs_nonneg _)
  have hae : a ≤ |e| := min_le_right _ _
  rcases lt_trichotomy 0 e with hpos | hz | hneg
  · have hdir : gain ≤ mean := by
      by_contra! h
      exact (not_lt_of_ge
        (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * gain)
          (sub_nonpos.mpr h.le))) hpos
    have hdelta : updated - gain = a * (1 - gain / 2) / 2 := by
      unfold updated IntrinsicSynapse.step IntrinsicSynapse.rate a
      rw [ite_eq_left hpos]
      ring
    have hd₀ : 0 ≤ updated - gain := by
      rw [hdelta]
      exact div_nonneg (mul_nonneg ha₀ (by linarith)) (by norm_num)
    have hd₂ : updated - gain ≤ 2 * (mean - gain) := calc
      _ = a * (1 - gain / 2) / 2 := hdelta
      _ ≤ a * 1 / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) ha₀) (by norm_num)
      _ ≤ |e| / 2 := by rw [mul_one]; exact div_le_div_of_nonneg_right hae (by norm_num)
      _ = gain * (mean - gain) := by rw [abs_of_pos hpos]; unfold e; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hg₂ (sub_nonneg.mpr hdir)
    nlinarith only [mul_nonneg hd₀ (sub_nonneg.mpr hd₂)]
  · have hn : updated = gain := by
      unfold updated
      rw [← hz, IntrinsicSynapse.neutral]
      ring
    rw [hn]
  · have hdir : mean ≤ gain := by
      by_contra! h
      exact (not_lt_of_ge
        (mul_nonneg (by positivity : 0 ≤ 2 * gain) (sub_nonneg.mpr h.le))) hneg
    have hdelta : gain - updated = a * (gain / 2) / 2 := by
      unfold updated IntrinsicSynapse.step IntrinsicSynapse.rate a
      rw [ite_eq_right (not_lt.mpr hneg.le)]
      ring
    have hd₀ : 0 ≤ gain - updated := by
      rw [hdelta]
      exact div_nonneg (mul_nonneg ha₀ (by positivity)) (by norm_num)
    have hd₂ : gain - updated ≤ 2 * (gain - mean) := calc
      _ = a * (gain / 2) / 2 := hdelta
      _ ≤ a * 1 / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) ha₀) (by norm_num)
      _ ≤ |e| / 2 := by rw [mul_one]; exact div_le_div_of_nonneg_right hae (by norm_num)
      _ = gain * (gain - mean) := by rw [abs_of_neg hneg]; unfold e; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hg₂ (sub_nonneg.mpr hdir)
    nlinarith only [mul_nonneg hd₀ (sub_nonneg.mpr hd₂)]

/-- The nonincrease result concerns the batch used to measure the evidence. -/
theorem step_batch_loss {ι : Type*} {batch : Finset ι} (hb : batch.Nonempty)
    (target : ι → ℝ) {gain : ℝ} (hg : gain ∈ Set.Icc (0 : ℝ) 2) :
    batchLoss batch target
        (2 * IntrinsicSynapse.step (gain / 2) (2 * gain * (meanGain batch target - gain)) (1 / 4)) ≤
      batchLoss batch target gain := by
  rw [batch_loss_decomposition hb, batch_loss_decomposition hb target gain]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (step_squared_deviation hg)
    (Nat.cast_nonneg _))

end Research.LocalDynamics.FixedTraceLearning
