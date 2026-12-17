import Research.Perception.StepTransfer

open Research.Perception StepTransfer MonocularParallax

-- Equal steps, a reversal and a common standstill all preserve magnitude.
example (x step : ℝ) :
    |shift 800 0 step x 4| = |shift 800 (0 + step) step x 4| :=
  (magnitude_transfer_iff (by norm_num) (by norm_num) 0 x step step).mpr rfl

example (x : ℝ) : |shift 800 0 0.2 x 4| = |shift 800 (0 + 0.2) (-0.2) x 4| :=
  (magnitude_transfer_iff (by norm_num) (by norm_num) 0 x 0.2 (-0.2)).mpr (by norm_num)

example (x : ℝ) : |shift 800 0 0 x 4| = |shift 800 (0 + 0) 0 x 4| :=
  (magnitude_transfer_iff (by norm_num) (by norm_num) 0 x 0 0).mpr rfl

-- Unequal lengths preserve strict rank but neither point's magnitude.
example (x y : ℝ) :
    |shift 800 0 0.2 y 8| < |shift 800 0 0.2 x 4| ∧
    |shift 800 (0 + 0.2) (-0.3) y 8| < |shift 800 (0 + 0.2) (-0.3) x 4| ∧
    |shift 800 0 0.2 x 4| ≠ |shift 800 (0 + 0.2) (-0.3) x 4| ∧
    |shift 800 0 0.2 y 8| ≠ |shift 800 (0 + 0.2) (-0.3) y 8| :=
  rank_without_size (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 x y

-- A stationary next camera destroys the strict ordering.
example (x y : ℝ) :
    |shift 800 0 0.2 y 8| < |shift 800 0 0.2 x 4| ∧
    ¬ |shift 800 0.2 0 y 8| < |shift 800 0.2 0 x 4| := by
  norm_num [lateral_shift]

example : ¬ ∃ read : Unit × Bool → Bool, ∀ i : Bool, read ((), true) = i :=
  middle_action_exclusion (fun _ => ()) (fun _ => true) id rfl rfl (by decide)

-- A differing first view can in principle separate the two target ranks.
example : ∃ read : Bool × Unit × Bool → Bool, ∀ i : Bool, read (i, (), true) = i :=
  ⟨Prod.fst, fun _ => rfl⟩
