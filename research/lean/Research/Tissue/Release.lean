import Research.Tissue.Stability

/-! Exact real-valued full depletion at each emission. After the first
release the recovered resource depends only on the latest interval. -/
namespace Research.Tissue
open scoped BigOperators

noncomputable def recoveredRelease (recovery interval : ℝ) : ℝ :=
    1 - Real.exp (-interval / recovery)

theorem recovered_release_bounds {recovery interval : ℝ}
    (hRecovery : 0 < recovery) (hInterval : 0 ≤ interval) :
    0 ≤ recoveredRelease recovery interval ∧ recoveredRelease recovery interval < 1 := by
  have hExp := Real.exp_pos (-interval / recovery)
  have hBound : Real.exp (-interval / recovery) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hInterval) hRecovery.le)
  unfold recoveredRelease
  exact ⟨by linarith, by linarith⟩

theorem recovered_release_interval_bound (recovery interval : ℝ) :
    recoveredRelease recovery interval ≤ interval / recovery := by
  unfold recoveredRelease
  have tangent := Real.add_one_le_exp (-interval / recovery)
  rw [neg_div] at tangent ⊢
  linarith only [tangent]

/-- The first fully recovered release contributes at most one unit.
All subsequent release in a window has a bound determined by elapsed
time, independently of how many emissions divide that time. -/
theorem burst_release_bound (recovery : ℝ) (intervals : List ℝ) :
    1 + (intervals.map (recoveredRelease recovery)).sum ≤
      1 + intervals.sum / recovery := by
  suffices h : (intervals.map (recoveredRelease recovery)).sum ≤ intervals.sum / recovery by
    linarith only [h]
  induction intervals with
  | nil => simp
  | cons interval rest ih =>
    simp only [List.map_cons, List.sum_cons, add_div]
    exact add_le_add (recovered_release_interval_bound recovery interval) ih

noncomputable def recharge (recovery interval remaining : ℝ) : ℝ :=
  remaining + (1 - remaining) * recoveredRelease recovery interval

theorem recharge_budget {recovery interval remaining : ℝ} (hRecovery : 0 < recovery)
    (hInterval : 0 ≤ interval) (hRemaining : remaining ∈ Set.Icc (0 : ℝ) 1) :
    recharge recovery interval remaining ∈ Set.Icc (0 : ℝ) 1 ∧
      recharge recovery interval remaining ≤ remaining + interval / recovery := by
  obtain ⟨hLow, hHigh⟩ := hRemaining
  obtain ⟨hNonnegative, hPartial⟩ := recovered_release_bounds hRecovery hInterval
  have room : 0 ≤ 1 - remaining := sub_nonneg.mpr hHigh
  have hMin := mul_nonneg room hNonnegative
  have hMax := mul_le_mul_of_nonneg_left hPartial.le room
  have hTime := mul_le_mul_of_nonneg_left
    (recovered_release_interval_bound recovery interval) room
  have hRate := mul_le_of_le_one_left (div_nonneg hInterval hRecovery.le)
    (show 1 - remaining ≤ 1 by linarith)
  unfold recharge
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  linarith only [hTime.trans hRate]

/-- Each event supplies the time since the preceding release and its current
utilization. The result holds the remaining resource and total release. -/
noncomputable def releaseThrough (recovery : ℝ) (remaining : ℝ) :
    List (ℝ × ℝ) → ℝ × ℝ
  | [] => (remaining, 0)
  | (interval, utilization) :: events =>
    let before := recharge recovery interval remaining
    let released := before * utilization
    let rest := releaseThrough recovery (before - released) events
    (rest.1, released + rest.2)

/-- Partial depletion preserves the same cumulative resource bound, even
when each event has a different utilization in the valid range. -/
theorem partial_release_budget {recovery : ℝ} (hRecovery : 0 < recovery)
    (events : List (ℝ × ℝ)) (remaining : ℝ) (hRemaining : remaining ∈ Set.Icc (0 : ℝ) 1)
    (valid : ∀ event ∈ events, 0 ≤ event.1 ∧ event.2 ∈ Set.Icc (0 : ℝ) 1) :
    (releaseThrough recovery remaining events).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (releaseThrough recovery remaining events).1 + (releaseThrough recovery remaining events).2 ≤
        remaining + (events.map Prod.fst).sum / recovery := by
  induction events generalizing remaining with
  | nil => simpa [releaseThrough] using hRemaining
  | cons event events ih =>
    obtain ⟨interval, utilization⟩ := event
    obtain ⟨hInterval, hUtilization⟩ := valid (interval, utilization) (by simp)
    obtain ⟨hInRange, hRefill⟩ := recharge_budget hRecovery hInterval hRemaining
    let before := recharge recovery interval remaining
    have hReleased : 0 ≤ before * utilization := mul_nonneg hInRange.1 hUtilization.1
    have hBound : before * utilization ≤ before := mul_le_of_le_one_right hInRange.1 hUtilization.2
    have hNext : before - before * utilization ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hBound, (sub_le_self before hReleased).trans hInRange.2⟩
    obtain ⟨hEnd, hSpent⟩ := ih _ hNext (fun event he => valid event (by simp [he]))
    simp only [releaseThrough, List.map_cons, List.sum_cons, add_div]
    refine ⟨hEnd, ?_⟩
    dsimp [before] at hSpent ⊢
    linarith only [hSpent, hRefill]

end Research.Tissue
