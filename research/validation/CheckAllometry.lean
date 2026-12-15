import Research.Allometry

/-! LR-0076. Volume units, microseconds and normalized masses. -/
open Research.Allometry Geometry Wiring RegionalGrowth Relations

example : density (8*256) (2^3*8) = density 256 8 := by
  rw [same_density_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num
example : density (4*256) 8 / density 256 8 = 4 := fixed_volume (by norm_num) (by norm_num)
example : ¬ (density (4*256) 8 = density 256 8) := by norm_num [density]
example : transit 1 1000 0.2 0.001 1 < 1400 ∧ ¬ (transit 1 1000 0.2 0.001 2 < 1400) := by
  norm_num [transit]
example : ⌈2*(0.2004:ℝ)/(2*0.001)⌉ = ⌈(0.2004:ℝ)/0.001⌉ := scaled_speed _ _ (by norm_num)
example : (8:ℝ)*16/511 < 8*16/255 := dilution (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : (8:ℝ)*16/512 = 8*8/256 := by norm_num
example : (1:ℝ)/2 < ((1:ℝ)*4^(1:ℝ))/(2*4^((1:ℝ)/2)) :=
  faster_region (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : ¬ ∃ x y : ℝ, x ∈ Set.Icc 4 8 ∧ y ∈ Set.Icc 5 10 ∧ x+y=8 := by
  rw [split_feasible]
  norm_num
example : ∃ x y : ℝ, x ∈ Set.Icc 4 8 ∧ y ∈ Set.Icc 5 10 ∧ x+y=9 := by
  rw [split_feasible]
  norm_num
example : ¬ ∃ x, step 1 1 x = x := by rw [unit_consistency]; norm_num
example (x : ℝ) : step 0 1 x = x := by simp [step]
example (x : ℝ) : step 1 (1/2) x = x ↔ x = 2 := by
  rw [unique_if_nonunit _ _ _ (by norm_num)]
  norm_num
