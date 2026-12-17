import Research.ActionChoice.MotorInput

open Research.ActionChoice.MotorInput
open Research.Perception.RelayAdaptation

example : packetAt (fun _ => 1) 101 100 (3 / 10) = 0 :=
  late_packet_zero _ _ (by decide)

example : packetAt (fun _ => 1) 100 100 (3 / 10) = 3 / 10 := by
  norm_num [packetAt]

example : fires 1 (1 / 20) (1 / 4 + 9 / 10) (1 / 20 + 1 / 20) := by
  rw [survives_iff]
  norm_num

example : ¬ fires 1 (1 / 20) (1 / 4 + 9 / 10) (1 / 20 + 51 / 1000) := by
  rw [survives_iff]
  norm_num

example : packetMass (Finset.univ : Finset Bool) (fun late => if late then 100 else 80)
    (fun p => (1 / 4 : ℝ) * if p then 7 / 8 else 1 / 4)
    (fun age => if age = 0 then 1 else 1 / 2) 100 = 1 / 4 := by
  rw [mass_scale, two_packets _ _ _ (by decide) (by simp)]
  norm_num [Research.Perception.PulseIntegration.drive]

example : fires (15 / 16) 0 (Research.Perception.PulseIntegration.drive (1 / 2) (1 / 4) (7 / 8))
    (1 / 16) ∧
    ¬ fires (15 / 16) 0 (Research.Perception.PulseIntegration.drive (1 / 2) (7 / 8) (1 / 4))
      (1 / 16) := by
  norm_num [transfer_iff, Research.Perception.PulseIntegration.drive]
