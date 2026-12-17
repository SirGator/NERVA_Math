module

public import Research.LocalDynamics.Replay

@[expose] public section

/-! A single persistent excitatory contact with a fixed cap. The fold
contains only weight deltas already committed by a subsequent arrival.
It uses exact real arithmetic and no other source of weight changes. -/
namespace Research.ActionChoice.ArrivalLearning

/-- Eligible decisions are indexed by the earlier of two consecutive
arrivals on the same candidate contact. The last arrival stays pending. -/
def eligible (window : ℕ) (tick : ℕ → ℕ) (arrivals : ℕ) : Finset ℕ :=
  (Finset.range (arrivals - 1)).filter (fun i => tick i + window ≤ tick (i + 1))

/-- Sufficiently spaced arrivals complete exactly one fewer timing windows
than there are arrivals, including an empty or single-arrival prefix. -/
theorem eligible_of_spaced (window : ℕ) (tick : ℕ → ℕ) (arrivals : ℕ)
    (spaced : ∀ i < arrivals - 1, tick i + window ≤ tick (i + 1)) :
    (eligible window tick arrivals).card = arrivals - 1 := by
  have whole : eligible window tick arrivals = Finset.range (arrivals - 1) :=
    Finset.filter_eq_self.mpr fun i atI => spaced i (Finset.mem_range.mp atI)
  rw [whole, Finset.card_range]

noncomputable section

def clip (cap value : ℝ) : ℝ := max 0 (min cap value)

def weight (cap start : ℝ) (commits : List ℝ) : ℝ :=
  commits.foldl (fun w step => clip cap (w + step)) start

theorem stays_bounded {cap start : ℝ} (initial : start ∈ Set.Icc 0 cap)
    (commits : List ℝ) : weight cap start commits ∈ Set.Icc 0 cap := by
  induction commits generalizing start with
  | nil => exact initial
  | cons step rest ih =>
    exact ih ⟨le_max_left _ _, max_le (initial.1.trans initial.2) (min_le_left _ _)⟩

private theorem replicate_step (cap start step : ℝ) (n : ℕ) :
    weight cap start (List.replicate (n + 1) step) =
      clip cap (weight cap start (List.replicate n step) + step) := by
  simp [weight, List.replicate_succ']

/-- A series of committed confirmations approaches the upper cap. -/
theorem confirmed {cap start gain : ℝ} (initial : start ∈ Set.Icc 0 cap)
    (increment : 0 ≤ gain) (n : ℕ) :
    weight cap start (List.replicate n gain) = min cap (start + (n : ℝ) * gain) := by
  let strengthen := LocalDynamics.Replay.strengthen start gain cap
  have same (k : ℕ) : weight cap start (List.replicate k gain) = strengthen k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have floor := (stays_bounded initial (List.replicate k gain)).1
      rw [replicate_step, clip, max_eq_right (le_min (initial.1.trans initial.2)
        (add_nonneg floor increment)), ih]
      rfl
  exact (same n).trans (LocalDynamics.Replay.accumulated initial.2 increment n)

/-- A series of committed absences reaches zero without changing sign. -/
theorem unconfirmed {cap start loss : ℝ} (initial : start ∈ Set.Icc 0 cap)
    (decrement : 0 ≤ loss) (n : ℕ) :
    weight cap start (List.replicate n (-loss)) = max 0 (start - (n : ℝ) * loss) := by
  induction n with
  | zero => simp [weight, max_eq_right initial.1]
  | succ n ih =>
    have top := (stays_bounded initial (List.replicate n (-loss))).2
    rw [replicate_step, clip, min_eq_right (by linarith), ih]
    push_cast
    rw [← max_add_add_right, ← max_assoc, max_eq_left (by linarith : 0 + -loss ≤ 0)]
    congr 1
    ring

/-- To get strictly below a positive weight threshold, the cumulative
unconfirmed decrement must strictly exceed the starting margin. -/
theorem below_after_unconfirmed {cap start loss threshold : ℝ}
    (initial : start ∈ Set.Icc 0 cap) (decrement : 0 ≤ loss) (positive : 0 < threshold)
    (n : ℕ) : weight cap start (List.replicate n (-loss)) < threshold ↔
      start - threshold < (n : ℝ) * loss := by
  rw [unconfirmed initial decrement, max_lt_iff]
  constructor
  · intro ⟨_, h⟩
    linarith
  · intro h
    exact ⟨positive, by linarith⟩

/-- The two histories each contain one confirmation and one absence.
Upper clipping discards the first gain in only one order. -/
theorem same_counts_different_weight :
    weight (3 / 4) (3 / 4) [0.030, -0.022] = 0.728 ∧
      weight (3 / 4) (3 / 4) [-0.022, 0.030] = 0.750 := by
  norm_num [weight, clip, max_def, min_def]

end

end Research.ActionChoice.ArrivalLearning
