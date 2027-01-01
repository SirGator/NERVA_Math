module

public import Mathlib

@[expose] public section

/-! E-25 studies a target cue and two independently crossed additive disturbances. -/
namespace Research.LocalDynamics.InterferenceGap

noncomputable def bit (active : Bool) : ℝ :=
  if active then 1 else 0

/-- The target cue has coefficient `a`. The two net disturbance coefficients
`r` and `s` may be either excitatory or inhibitory. -/
noncomputable def residual (a r s : ℝ) (x b c : Bool) : ℝ :=
  a * bit x + r * bit b + s * bit c

noncomputable def positiveMin (a r s : ℝ) : ℝ :=
  a + min 0 r + min 0 s

noncomputable def negativeMax (r s : ℝ) : ℝ :=
  max 0 r + max 0 s

/-- The gap compares the weakest target response with the strongest response
in the absence of the target. -/
noncomputable def gap (a r s : ℝ) : ℝ :=
  positiveMin a r s - negativeMax r s

private theorem bit_bounds (r : ℝ) (b : Bool) :
    min 0 r ≤ r * bit b ∧ r * bit b ≤ max 0 r := by
  cases b <;> simp [bit]

private theorem bit_attains_min (r : ℝ) : ∃ b : Bool, r * bit b = min 0 r := by
  by_cases h : r ≤ 0
  · exact ⟨true, by simp [bit, min_eq_right h]⟩
  · exact ⟨false, by simp [bit, min_eq_left (le_of_not_ge h)]⟩

private theorem bit_attains_max (r : ℝ) : ∃ b : Bool, r * bit b = max 0 r := by
  by_cases h : 0 ≤ r
  · exact ⟨true, by simp [bit, max_eq_right h]⟩
  · exact ⟨false, by simp [bit, max_eq_left (le_of_not_ge h)]⟩

theorem positive_lower_bound (a r s : ℝ) (b c : Bool) :
    positiveMin a r s ≤ residual a r s true b c := by
  simpa [positiveMin, residual, bit] using
    add_le_add (add_le_add le_rfl (bit_bounds r b).1) (bit_bounds s c).1

theorem negative_upper_bound (a r s : ℝ) (b c : Bool) :
    residual a r s false b c ≤ negativeMax r s := by
  simpa [negativeMax, residual, bit] using add_le_add (bit_bounds r b).2 (bit_bounds s c).2

theorem positive_min_attained (a r s : ℝ) :
    ∃ b c : Bool, residual a r s true b c = positiveMin a r s := by
  obtain ⟨b, hb⟩ := bit_attains_min r
  obtain ⟨c, hc⟩ := bit_attains_min s
  refine ⟨b, c, ?_⟩
  simp only [residual, positiveMin]
  rw [hb, hc]
  simp [bit]

theorem negative_max_attained (a r s : ℝ) :
    ∃ b c : Bool, residual a r s false b c = negativeMax r s := by
  obtain ⟨b, hb⟩ := bit_attains_max r
  obtain ⟨c, hc⟩ := bit_attains_max s
  refine ⟨b, c, ?_⟩
  simp only [residual, negativeMax]
  rw [hb, hc]
  simp [bit]

theorem gap_eq (a r s : ℝ) :
    gap a r s = a - |r| - |s| := by
  have split (t : ℝ) : min 0 t - max 0 t = -|t| := by
    by_cases h : 0 ≤ t
    · simp [min_eq_left h, max_eq_right h, abs_of_nonneg h]
    · simp [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h),
        abs_of_nonpos (le_of_not_ge h)]
  unfold gap positiveMin negativeMax
  linarith only [split r, split s]

/-- A single threshold can separate all crossed cases exactly when the gap
is strictly positive. -/
theorem threshold_separates_iff (a r s : ℝ) :
    (∃ threshold : ℝ,
      (∀ b c : Bool, threshold ≤ residual a r s true b c) ∧
      (∀ b c : Bool, residual a r s false b c < threshold)) ↔ 0 < gap a r s := by
  constructor
  · rintro ⟨threshold, hpos, hneg⟩
    obtain ⟨pb, pc, hp⟩ := positive_min_attained a r s
    obtain ⟨nb, nc, hn⟩ := negative_max_attained a r s
    have hl := hpos pb pc
    have hu := hneg nb nc
    rw [hp] at hl
    rw [hn] at hu
    exact sub_pos.mpr (hu.trans_le hl)
  · intro h
    have hp : negativeMax r s < positiveMin a r s := sub_pos.mp h
    refine ⟨positiveMin a r s, positive_lower_bound a r s, ?_⟩
    exact fun b c => (negative_upper_bound a r s b c).trans_lt hp

/-- Swapping the two available inhibitory magnitudes leaves a negative gap,
even if direct inhibition of the target is disabled. -/
theorem swap_gap_bound {h gB gC : ℝ} (hh : 0 ≤ h)
    (hB : gB = 0 ∨ gB = 5 / 4) (hC : gC = 0 ∨ gC = 1 / 2) :
    gap (1 - h) (1 / 2 - gB) (5 / 4 - gC) ≤ -(1 / 4 : ℝ) := by
  rw [gap_eq]
  rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
    norm_num <;> linarith only [hh]

theorem recovered_gap :
    gap 1 (1 / 2 - 1 / 2) (5 / 4 - 5 / 4) = 1 := by
  norm_num [gap_eq]

end Research.LocalDynamics.InterferenceGap
