import Research.ActionChoice.ArrivalLearning

open Research.ActionChoice.ArrivalLearning

example (arrivals : ℕ) :
    (eligible 8_000 (fun i => 26_375 + 64_000 * i) arrivals).card = arrivals - 1 :=
  eligible_of_spaced _ _ _ (by intro i _; omega)

example : (eligible 8_000 (fun i => 2_000 * i) 4).card = 0 := by decide

example : weight (3 / 4) 0.050 (List.replicate 23 0.030) = 0.740 ∧
    weight (3 / 4) 0.050 (List.replicate 24 0.030) = 0.750 := by
  have initial : (0.050 : ℝ) ∈ Set.Icc 0 (3 / 4) := by norm_num
  rw [confirmed initial (by norm_num), confirmed initial (by norm_num)]
  norm_num [min_def]

example : ¬ weight (3 / 4) (3 / 4) (List.replicate 15 (-0.022)) < 0.400 ∧
    weight (3 / 4) (3 / 4) (List.replicate 16 (-0.022)) < 0.400 := by
  have initial : (3 / 4 : ℝ) ∈ Set.Icc 0 (3 / 4) := by norm_num
  rw [below_after_unconfirmed initial (by norm_num) (by norm_num),
    below_after_unconfirmed initial (by norm_num) (by norm_num)]
  norm_num
