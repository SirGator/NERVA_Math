module

public import Mathlib

@[expose] public section

namespace Research.LocalDynamics.InhibitoryGain

/-- Twice the signed readout margin when all four groups are represented.
The inhibition acts on the groups with the candidate input present. -/
noncomputable def gap (p₀ p₁ n₀ n₁ gain : ℝ) : ℝ :=
  min p₀ (p₁ - gain) - max n₀ (n₁ - gain)

/-- The smallest nonnegative gain on the optimal plateau, or zero when
the whole unconstrained plateau requires negative gain. -/
noncomputable def bestGain (p₀ p₁ n₀ n₁ : ℝ) : ℝ :=
  max 0 (min (p₁ - p₀) (n₁ - n₀))

/-- The gap falls linearly outside the unconstrained optimal interval. -/
noncomputable def offsetFromPlateau (lower upper gain : ℝ) : ℝ :=
  min 0 (gain - lower) + min 0 (upper - gain)

private theorem ordered_profile (a b gain : ℝ) :
    min gain a - max gain b =
      min 0 (a - b) + offsetFromPlateau (min a b) (max a b) gain := by
  unfold offsetFromPlateau
  by_cases hab : a ≤ b
  · rw [min_eq_left hab, max_eq_right hab, min_eq_right (sub_nonpos.mpr hab)]
    by_cases hga : gain ≤ a
    · have hgb := hga.trans hab
      rw [min_eq_left hga, max_eq_right hgb, min_eq_right (sub_nonpos.mpr hga),
        min_eq_left (sub_nonneg.mpr hgb)]
      ring
    · have hag := le_of_not_ge hga
      by_cases hgb : gain ≤ b
      · rw [min_eq_right hag, max_eq_right hgb, min_eq_left (sub_nonneg.mpr hag),
          min_eq_left (sub_nonneg.mpr hgb)]
        ring
      · have hbg := le_of_not_ge hgb
        rw [min_eq_right hag, max_eq_left hbg, min_eq_left (sub_nonneg.mpr hag),
          min_eq_right (sub_nonpos.mpr hbg)]
        ring
  · have hba := le_of_not_ge hab
    rw [min_eq_right hba, max_eq_left hba, min_eq_left (sub_nonneg.mpr hba)]
    by_cases hgb : gain ≤ b
    · have hga := hgb.trans hba
      rw [min_eq_left hga, max_eq_right hgb, min_eq_right (sub_nonpos.mpr hgb),
        min_eq_left (sub_nonneg.mpr hga)]
      ring
    · have hbg := le_of_not_ge hgb
      by_cases hga : gain ≤ a
      · rw [min_eq_left hga, max_eq_left hbg, min_eq_left (sub_nonneg.mpr hbg),
          min_eq_left (sub_nonneg.mpr hga)]
        ring
      · have hag := le_of_not_ge hga
        rw [min_eq_right hag, max_eq_left hbg, min_eq_left (sub_nonneg.mpr hbg),
          min_eq_right (sub_nonpos.mpr hag)]
        ring

theorem gap_profile (p₀ p₁ n₀ n₁ gain : ℝ) :
    gap p₀ p₁ n₀ n₁ gain = p₀ - n₀ + min 0 ((p₁ - p₀) - (n₁ - n₀)) +
      offsetFromPlateau (min (p₁ - p₀) (n₁ - n₀)) (max (p₁ - p₀) (n₁ - n₀)) gain := by
  have hp : min gain (p₁ - p₀) + p₀ - gain = min p₀ (p₁ - gain) := by
    rw [← min_add_add_right, ← min_sub_sub_right]
    congr 1 <;> ring
  have hn : max gain (n₁ - n₀) + n₀ - gain = max n₀ (n₁ - gain) := by
    rw [← max_add_add_right, ← max_sub_sub_right]
    congr 1 <;> ring
  have hshape := ordered_profile (p₁ - p₀) (n₁ - n₀) gain
  unfold gap
  rw [← hp, ← hn]
  linarith only [hshape]

private theorem offset_nonpos (lower upper gain : ℝ) :
    offsetFromPlateau lower upper gain ≤ 0 :=
  add_nonpos (min_le_left _ _) (min_le_left _ _)

private theorem offset_zero_iff (lower upper gain : ℝ) :
    offsetFromPlateau lower upper gain = 0 ↔ gain ∈ Set.Icc lower upper := by
  constructor
  · intro h
    change min 0 (gain - lower) + min 0 (upper - gain) = 0 at h
    exact ⟨by linarith only [h, min_le_right 0 (gain - lower), min_le_left 0 (upper - gain)],
      by linarith only [h, min_le_left 0 (gain - lower), min_le_right 0 (upper - gain)]⟩
  · intro h
    simp [offsetFromPlateau, min_eq_left (sub_nonneg.mpr h.1),
      min_eq_left (sub_nonneg.mpr h.2)]

private theorem feasible_profile {lower upper gain : ℝ} (horder : lower ≤ upper) (hg : 0 ≤ gain) :
    offsetFromPlateau lower upper gain ≤ offsetFromPlateau lower upper (max 0 lower) ∧
    (offsetFromPlateau lower upper gain = offsetFromPlateau lower upper (max 0 lower) ↔
      gain ∈ Set.Icc (max 0 lower) (max 0 upper)) := by
  by_cases hu : 0 ≤ upper
  · have hopt := (offset_zero_iff lower upper (max 0 lower)).2
      ⟨le_max_right _ _, max_le hu horder⟩
    rw [hopt, max_eq_right hu, offset_zero_iff]
    exact ⟨offset_nonpos _ _ _, ⟨fun h => ⟨max_le hg h.1, h.2⟩,
      fun h => ⟨(le_max_right _ _).trans h.1, h.2⟩⟩⟩
  · have hu₀ : upper ≤ 0 := le_of_lt (lt_of_not_ge hu)
    have hl₀ := horder.trans hu₀
    have htail (g : ℝ) (h : 0 ≤ g) : offsetFromPlateau lower upper g = upper - g := by
      simp [offsetFromPlateau, min_eq_left (sub_nonneg.mpr (hl₀.trans h)),
        min_eq_right (sub_nonpos.mpr (hu₀.trans h))]
    rw [max_eq_left hl₀, max_eq_left hu₀, htail gain hg, htail 0 (le_refl 0)]
    constructor
    · linarith only [hg]
    · change upper - gain = upper - 0 ↔ 0 ≤ gain ∧ gain ≤ 0
      constructor
      · intro h
        exact ⟨hg, by linarith only [h]⟩
      · intro h
        linarith only [h.1, h.2]

theorem best_gain_nonneg (p₀ p₁ n₀ n₁ : ℝ) : 0 ≤ bestGain p₀ p₁ n₀ n₁ :=
  le_max_left _ _

theorem best_gain_maximizes {p₀ p₁ n₀ n₁ gain : ℝ} (hg : 0 ≤ gain) :
    gap p₀ p₁ n₀ n₁ gain ≤ gap p₀ p₁ n₀ n₁ (bestGain p₀ p₁ n₀ n₁) := by
  have horder : min (p₁ - p₀) (n₁ - n₀) ≤ max (p₁ - p₀) (n₁ - n₀) := min_le_max
  have h := (feasible_profile horder hg).1
  rw [gap_profile, gap_profile, bestGain]
  linarith only [h]

/-- Every nonnegative maximizer lies in the clipped plateau. -/
theorem maximizers_iff {p₀ p₁ n₀ n₁ gain : ℝ} (hg : 0 ≤ gain) :
    gap p₀ p₁ n₀ n₁ gain = gap p₀ p₁ n₀ n₁ (bestGain p₀ p₁ n₀ n₁) ↔
      gain ∈ Set.Icc (bestGain p₀ p₁ n₀ n₁) (max 0 (max (p₁ - p₀) (n₁ - n₀))) := by
  have horder : min (p₁ - p₀) (n₁ - n₀) ≤ max (p₁ - p₀) (n₁ - n₀) := min_le_max
  have hprofile := (feasible_profile horder hg).2
  rw [gap_profile, gap_profile, bestGain]
  exact ⟨fun h => hprofile.mp (by linarith only [h]), fun h => by rw [hprofile.mpr h]⟩

theorem best_gain_least_maximizer {p₀ p₁ n₀ n₁ gain : ℝ} (hg : 0 ≤ gain)
    (hmax : ∀ g, 0 ≤ g → gap p₀ p₁ n₀ n₁ g ≤ gap p₀ p₁ n₀ n₁ gain) :
    bestGain p₀ p₁ n₀ n₁ ≤ gain :=
  ((maximizers_iff hg).1 (le_antisymm (best_gain_maximizes hg)
    (hmax _ (best_gain_nonneg p₀ p₁ n₀ n₁)))).1

/-- Before the lower plateau endpoint, a unit of inhibition improves the
doubled margin by one unit. Below zero the optimum cannot improve on zero. -/
theorem improvement_eq_gain (p₀ p₁ n₀ n₁ : ℝ) :
    gap p₀ p₁ n₀ n₁ (bestGain p₀ p₁ n₀ n₁) - gap p₀ p₁ n₀ n₁ 0 =
      bestGain p₀ p₁ n₀ n₁ := by
  by_cases hl : min (p₁ - p₀) (n₁ - n₀) ≤ 0
  · simp [bestGain, max_eq_left hl]
  · have hl₀ := le_of_lt (lt_of_not_ge hl)
    have horder : min (p₁ - p₀) (n₁ - n₀) ≤ max (p₁ - p₀) (n₁ - n₀) := min_le_max
    have hu₀ := hl₀.trans horder
    rw [gap_profile, gap_profile, bestGain, max_eq_right hl₀]
    simp [offsetFromPlateau, min_eq_left hu₀, min_eq_right (neg_nonpos.mpr hl₀)]

theorem positive_improvement_iff (p₀ p₁ n₀ n₁ : ℝ) :
    0 < gap p₀ p₁ n₀ n₁ (bestGain p₀ p₁ n₀ n₁) - gap p₀ p₁ n₀ n₁ 0 ↔
      0 < p₁ - p₀ ∧ 0 < n₁ - n₀ := by
  rw [improvement_eq_gain, bestGain, lt_max_iff, lt_min_iff]
  simp

/-- With drive y + b z, a candidate that always copies z has the same
four extrema as z itself. The optimal magnitude cancels the disturbance. -/
theorem coupled_gain {b : ℝ} (hb : 0 ≤ b) :
    bestGain 1 (1 + b) 0 b = b ∧ gap 1 (1 + b) 0 b b = 1 := by
  simp [bestGain, gap, max_eq_right hb]

/-- When the copy and z vary independently, the two positive minima
coincide, as do the negative maxima. Any positive gain now hurts. -/
theorem crossed_proxy {b gain : ℝ} (hg : 0 ≤ gain) :
    bestGain 1 1 b b = 0 ∧ gap 1 1 b b gain = gap 1 1 b b 0 - gain := by
  constructor
  · simp [bestGain]
  · unfold gap
    rw [min_eq_right (sub_le_self 1 hg), max_eq_left (sub_le_self b hg)]
    simp only [sub_zero, min_self, max_self]
    ring

end Research.LocalDynamics.InhibitoryGain
