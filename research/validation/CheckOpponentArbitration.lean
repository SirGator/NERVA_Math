import Research.ActionChoice.OpponentArbitration

open Research.ActionChoice.OpponentArbitration

-- A candidate below the original leader can win when left eligible and untouched.
example : strictWinner (afterOpponent (3 : ℤ) 2 4 2) (afterOpponent (3 : ℤ) (-3) 5 2) 4 := by
  norm_num [afterOpponent, strictWinner]

-- The same brake delivered to both candidates preserves their ranking.
example : ¬ strictWinner ((4 : ℝ) - 2) (5 - 2) 2 := by
  norm_num [strictWinner]

-- A delivered brake equal to the old gap produces a tie.
example : ¬ strictWinner (4 : ℝ) (5 - 1) 4 := by
  norm_num [switch_iff, strictWinner]

-- A candidate can be stronger after braking and still fail the threshold.
example : ¬ strictWinner (1 : ℝ) (5 - 5) 2 := by
  norm_num [strictWinner]

-- A possible recovery takes two ticks with half retained after each tick.
example : ¬ strictWinner (5 - 2 * ((1 : ℝ) / 2) ^ (1 : ℕ)) 4 4 ∧
    strictWinner (5 - 2 * ((1 : ℝ) / 2) ^ (2 : ℕ)) 4 4 := by
  norm_num [strictWinner]

-- A candidate exactly at threshold never becomes eligible under residual brake.
example (n : ℕ) : ¬ strictWinner (4 - ((1 : ℝ) / 2) ^ n) 3 4 := by
  intro selected
  have remaining : 0 < ((1 : ℝ) / 2) ^ n := by positivity
  linarith [selected.1]

-- Merging both preparations leaves the same input for either required response.
example (route : ℤ → Bool) : ¬ (route 4 = false ∧ route 4 = true) := by
  exact (merged_forecasts_cannot_attribute (3 : ℤ) 7 (by norm_num) route).2
