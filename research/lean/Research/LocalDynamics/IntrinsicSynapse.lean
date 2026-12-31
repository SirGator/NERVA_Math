module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.IntrinsicSynapse

/-- Compare predictions of a delayed local observation with and without the
current contribution, holding the rest of the current state fixed. -/
noncomputable def evidence (u c observation : ℝ) : ℝ :=
  (observation - (u - c)) ^ 2 - (observation - u) ^ 2

theorem evidence_factor (u c observation : ℝ) :
    evidence u c observation = c * (2 * (observation - (u - c)) - c) := by
  unfold evidence
  ring

/-- The deletion score is a finite difference. Subtract its quadratic
term to obtain the local slope for scaling the current contribution. -/
noncomputable def directionalEvidence (u c observation : ℝ) : ℝ :=
  evidence u c observation - c ^ 2

theorem directionalEvidence_eq (u c observation : ℝ) :
    directionalEvidence u c observation = 2 * c * (observation - u) := by
  unfold directionalEvidence evidence
  ring

/-- Pair the same current input with opposite residual observations. Their
linear terms cancel, leaving the contribution's quadratic prediction cost. -/
theorem balanced_background (baseline c residual : ℝ) :
    (directionalEvidence (baseline + c) c (baseline + residual) +
      directionalEvidence (baseline + c) c (baseline - residual)) / 2 = -2 * c ^ 2 := by
  simp only [directionalEvidence_eq]
  ring

/-- Normalize after averaging, so exactly balanced windows stay neutral. -/
noncomputable def rate (mean gain : ℝ) : ℝ :=
  gain * min 1 |mean|

/-- The state is a magnitude. The sign of a connection belongs to its input.
Hold the magnitude fixed while collecting a window of evidence. -/
noncomputable def step (w mean gain : ℝ) : ℝ :=
  w + rate mean gain * ((if 0 < mean then 1 else 0) - w)

theorem neutral (w gain : ℝ) : step w 0 gain = w := by
  simp [step, rate]

theorem rate_bounds {mean gain : ℝ} (hg : gain ∈ Set.Icc (0 : ℝ) 1) :
    rate mean gain ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rate
  exact ⟨mul_nonneg hg.1 (le_min zero_le_one (abs_nonneg _)),
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hg.1).trans (by simpa using hg.2)⟩

theorem invariant {w mean gain : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hg : gain ∈ Set.Icc (0 : ℝ) 1) :
    step w mean gain ∈ Set.Icc (0 : ℝ) 1 := by
  have hr := rate_bounds (mean := mean) hg
  have h₀ : 0 ≤ rate mean gain := hr.1
  have h₁ : 0 ≤ 1 - rate mean gain := sub_nonneg.mpr hr.2
  have hw₀ : 0 ≤ w := hw.1
  have hw₁ : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  unfold step
  split_ifs
  · exact ⟨by linarith [mul_nonneg h₀ hw₁], by nlinarith [mul_nonneg h₁ hw₁]⟩
  · exact ⟨by nlinarith [mul_nonneg h₁ hw₀], by nlinarith [mul_nonneg h₀ hw₀]⟩

theorem strengthens {w mean gain : ℝ} (hw : w < 1)
    (hm : 0 < mean) (hg : 0 < gain) : w < step w mean gain := by
  have hr : 0 < rate mean gain :=
    mul_pos hg (lt_min zero_lt_one (abs_pos.mpr (ne_of_gt hm)))
  unfold step
  simp only [ite_eq_left hm]
  linarith [mul_pos hr (sub_pos.mpr hw)]

theorem weakens {w mean gain : ℝ} (hw : 0 < w)
    (hm : mean < 0) (hg : 0 < gain) : step w mean gain < w := by
  have hr : 0 < rate mean gain :=
    mul_pos hg (lt_min zero_lt_one (abs_pos.mpr (ne_of_lt hm)))
  have delta := mul_neg_of_pos_of_neg hr (sub_neg.mpr hw)
  unfold step
  simp only [ite_eq_right (not_lt.mpr hm.le)]
  linarith

/-- With a fixed observation error in the absence of the input, increasing
a positive contribution past twice that error makes its evidence negative. -/
theorem overshoot {baseline c observation : ℝ} (hc : 0 < c)
    (h : 2 * (observation - baseline) < c) :
    evidence (baseline + c) c observation < 0 := by
  rw [evidence_factor, add_sub_cancel_right]
  exact mul_neg_of_pos_of_neg hc (sub_neg.mpr h)

end Research.LocalDynamics.IntrinsicSynapse
