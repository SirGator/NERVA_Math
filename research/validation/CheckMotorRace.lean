import Research.ActionChoice.MotorRace

open Research.ActionChoice.MotorRace

example : ¬ mayArriveBy 1000 210 180 1389 := by
  rw [may_arrive_by_iff]
  decide

example : mayArriveBy 1000 210 180 1390 :=
  (may_arrive_by_iff _ _ _ _).2 (by decide)

-- A short gap between quorums can still allow a fresh inhibitory arrival.
example : mayArriveBy 650 210 180 (1000 + 50) := by
  rw [quorum_deadline_iff (by decide : 650 + 350 = 1000)]
  decide

example : ¬ mayArriveBy 1000 20 20 1039 ∧ mayArriveBy 1000 20 20 1040 := by
  simp [may_arrive_by_iff]

example (retention : ℝ) (passive : retention ≤ 1) :
    ¬ Research.Perception.RelayAdaptation.fires 1 0 (retention * (58 / 100)) 0 :=
  single_passive_pulse_quiet (by norm_num) (by norm_num) passive

example : Research.Perception.RelayAdaptation.fires (55 / 100) 0 (58 / 100) 0 := by
  norm_num [Research.Perception.RelayAdaptation.transfer_iff]
