import Research.Perception.PulseIntegration

open Research.Perception.PulseIntegration
open Research.Perception.RelayAdaptation

example : drive 1 (1 / 4) (7 / 8) = drive 1 (7 / 8) (1 / 4) :=
  no_leak_swap _ _

example : drive (1 / 2) (1 / 4) (7 / 8) = 1 ∧
    drive (1 / 2) (7 / 8) (1 / 4) = 11 / 16 := by
  norm_num [drive]

example : fires (7 / 8) 0 (drive (3 / 4) (1 / 2) (1 / 2)) 0 ∧
    ¬ fires (7 / 8) 0 (drive (1 / 2) (1 / 2) (1 / 2)) 0 := by
  rw [retention_band (by norm_num)]
  norm_num

example : robustSplit (7 / 8) 0 (1 / 16) 1 (11 / 16) (1 / 16) := by
  rw [robust_split_iff _ _ _ _ _ _ (by norm_num)]
  norm_num

example : ¬ robustSplit (7 / 8) 0 (1 / 16) 1 (7 / 8) (1 / 16) := by
  rw [robust_split_iff _ _ _ _ _ _ (by norm_num)]
  norm_num

example : sampledCode 1 (1 / 4) (drive (1 / 2) (1 / 4) (1 / 8)) =
    sampledCode 1 (1 / 2) (drive (1 / 2) (1 / 2) (1 / 8)) := by
  funext i
  by_cases h : i.2 = 0 <;> norm_num [sampledCode, h, drive]

example : sampledCode 1 (1 / 4) (drive (1 / 2) (1 / 4) 1) =
    sampledCode 1 (1 / 2) (drive (1 / 2) (1 / 2) 1) := by
  funext i
  by_cases h : i.2 = 0 <;> norm_num [sampledCode, h, drive]
