import Research.ActionChoice.BalancedMotor

open Research.ActionChoice BalancedMotor OpponentArbitration MotorInput

-- A matched packet arriving exactly at the comparison time cancels.
example (rest rival : ℝ) :
    rest + packetMass (Finset.range 2) (fun _ => 20_400) (fun _ => 0.125) (fun _ => 1) 20_400 -
    (rival + packetMass (Finset.range 2) (fun _ => 20_400) (fun _ => 0.125) (fun _ => 1) 20_400) =
      rest - rival := matched_cancel _ _ _ _ _ _ _ _ _ (by simp)

-- The reported count pairs are external inputs, not Lean-generated data.
example (a b : ℝ) (low : 33 * 0.120 ≤ a) (high : b ≤ 25 * 0.125) :
    strictWinner (a - b) (b - a) 0.18 :=
  robust_winner (by norm_num) low high (by norm_num)

example (a b : ℝ) (low : 29 * 0.120 ≤ a) (high : b ≤ 25 * 0.125) :
    quorum (a - b) 0.18 22_000 38_000 + 50 ≤ quorum (b - a) 0.18 22_000 38_000 :=
  (selection_iff (by norm_num) (by decide) (by decide)).mpr
    (robust_winner (by norm_num) low high (by norm_num))

example (a b : ℝ) (low : 33 * 0.120 ≤ a) (high : b ≤ 26 * 0.125) :
    strictWinner (a - b) (b - a) 0.18 :=
  robust_winner (by norm_num) low high (by norm_num)

example (a b : ℝ) (ha : 28 * 0.120 ≤ a ∧ a ≤ 28 * 0.125)
    (hb : 28 * 0.120 ≤ b ∧ b ≤ 28 * 0.125) :
    (¬ quorum (a - b) 0.18 22_000 38_000 + 50 ≤ quorum (b - a) 0.18 22_000 38_000) ∧
    (¬ quorum (b - a) 0.18 22_000 38_000 + 50 ≤ quorum (a - b) 0.18 22_000 38_000) := by
  rw [wait_iff (by norm_num) (by decide) (by decide), abs_lt]
  constructor <;> linarith

example : strictWinner (2 * 0.125 - 0) (0 - 2 * 0.125) 0.18 := by
  norm_num [strictWinner]

example : ¬strictWinner (0.125 - 0) (0 - 0.125) 0.18 := by
  norm_num [strictWinner]

-- With different delivered strengths even two excess events may not suffice.
example : ¬strictWinner (22 * 0.120 - 20 * 0.125) (20 * 0.125 - 22 * 0.120) 0.18 := by
  norm_num [strictWinner]

example : quorum 0.18 0.18 22_000 38_000 = 22_000 := by norm_num [quorum]

example : quorum 0 0.18 22_000 38_000 = 38_000 := by norm_num [quorum]

example : (0 : ℝ) ≤ 1 - 1 ∧ (0 : ℝ) ≤ 1 - 1 := by norm_num

example : strictWinner
    (packetAt (fun _ => 1) 20_400 20_400 0.125 - packetAt (fun _ => 1) 20_401 20_400 0.125)
    (packetAt (fun _ => 1) 20_400 20_400 0.125 - packetAt (fun _ => 1) 20_400 20_400 0.125)
    0.120 :=
  one_late_below_packet (by norm_num) (by norm_num) 20_400
