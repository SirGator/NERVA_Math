import Research.Perception.SensoryAdaptation

open Research.Perception.SensoryAdaptation
open Finset

example : residual (1/16 : ℝ) (fun _ => 1) 0 16 = (15/16 : ℝ)^16 := by
  rw [constant_residual]
  norm_num

example : residual (1/16 : ℝ) (fun _ => 1) 0 127 < (1/1000 : ℝ) := by
  rw [constant_residual]
  norm_num

example : (1 : ℝ) - update (1/16) 0 1 = 15/16 := by norm_num [update]

example :
    (1 - update (1/16) 0 1) - (1 - update (1/4) 0 1) = (3/16 : ℝ) := by
  norm_num [update]

def twoNeighbours (i : Bool) : Finset Bool := {!i}
def edge (i : Bool) : ℝ := if i then 1 else 0

example : readout twoNeighbours (1/16) (1/4) (fun _ => edge) edge 128 true = 1 := by
  rw [readout_persistent_spatial]
  norm_num [contrast, twoNeighbours, edge]

example : contrast twoNeighbours (fun _ => 64/255) true =
    contrast twoNeighbours (fun _ => 160/255) true := by
  rw [contrast_constant, contrast_constant]

example : readout twoNeighbours (1/16) (1/4) (fun t i => edge i + (t : ℝ))
    edge 128 true = 1 := by
  convert readout_common_history twoNeighbours (1/16) (1/4) 0 (fun _ => edge)
    edge (fun t => (t : ℝ)) 128 true using 1
  · simp
  · rw [readout_persistent_spatial]
    norm_num [contrast, twoNeighbours, edge]

example : mean2 0 1 = mean2 1 0 ∧ (0 : ℝ) ≠ 1 :=
  ⟨mean2_swap 0 1, by norm_num⟩

example : ¬ (∃ cut : ℝ, 971/1000 < cut ∧ cut ≤ 953/1000) := by
  rw [common_threshold_iff]
  norm_num

example : exposureRate 120 (exposureGain 2 2.4 90 45) 45 = 90 := by
  norm_num [exposureRate, exposureGain, max_def, min_def]

example : exposureRate 120 (exposureGain 2 2.4 90 25) 25 < 90 := by
  apply exposure_rate_lt_reference (limit := 2)
  · norm_num
  · exact exposure_gain_interval (by norm_num)
  · norm_num
