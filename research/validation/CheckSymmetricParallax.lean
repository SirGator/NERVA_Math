import Research.Perception.SymmetricParallax

open Research.Perception.MonocularParallax
open Research.Perception.SymmetricParallax

-- Scene A has its left point at Z=4 and its right point at Z=8.
-- Scene B preserves the initial bearings and swaps the two depths.
example :
    (project 1 0 (-(9 / 50) * 4) 4, project 1 0 ((9 / 50) * 8) 8) =
      (project 1 0 (-(9 / 50) * 8) 8, project 1 0 ((9 / 50) * 4) 4) ∧
    shift 1 0 (1 / 4) (-(9 / 50) * 4) 4 = -(1 / 16) ∧
    shift 1 0 (1 / 4) ((9 / 50) * 8) 8 = -(1 / 32) ∧
    shift 1 0 (-(1 / 4)) ((9 / 50) * 4) 4 = 1 / 16 ∧
    shift 1 0 (-(1 / 4)) (-(9 / 50) * 8) 8 = 1 / 32 := by
  norm_num [shift, project]

-- The two outer views of the moving single camera are separated by 1/2.
example :
    symmetricDisparity 1 0 (1 / 4) (-(9 / 50) * 4) 4 = 1 / 8 ∧
    symmetricDisparity 1 0 (1 / 4) ((9 / 50) * 8) 8 = 1 / 16 ∧
    symmetricDisparity 1 0 (1 / 4) (-(9 / 50) * 8) 8 = 1 / 16 ∧
    symmetricDisparity 1 0 (1 / 4) ((9 / 50) * 4) 4 = 1 / 8 := by
  norm_num [symmetricDisparity, project]

example : shift 1 0 0 (-(9 / 50) * 4) 4 = shift 1 0 0 ((9 / 50) * 8) 8 := by
  rw [zero_shift, zero_shift]

-- Pure yaw in both directions preserves all three horizontal observations
-- in the same depth swap, assuming these two rays are independently visible.
example :
    (yawSweep 1 (1 / 2) (1 / 24) (-(9 / 50)) 4,
      yawSweep 1 (1 / 2) (1 / 24) (9 / 50) 8) =
    (yawSweep 1 (1 / 2) (1 / 24) (-(9 / 50)) 8,
      yawSweep 1 (1 / 2) (1 / 24) (9 / 50) 4) := by
  apply congrArg₂ Prod.mk
  all_goals
    apply yawSweep_depth_independent <;>
      norm_num [Research.Perception.YawAmbiguity.Visible,
        Research.Perception.YawAmbiguity.image, abs_of_nonneg, abs_of_nonpos]

-- The symmetric yaw disparity is independent of which depth is attached
-- to either of the two mirrored bearings of the scene.
example :
    Research.Perception.YawAmbiguity.image (-(1 / 24)) (-(9 / 50)) -
      Research.Perception.YawAmbiguity.image (1 / 24) (-(9 / 50)) =
    Research.Perception.YawAmbiguity.image (-(1 / 24)) (9 / 50) -
      Research.Perception.YawAmbiguity.image (1 / 24) (9 / 50) :=
  yaw_mirror_disparity (1 / 24) (9 / 50)

-- Rays outside the fixed horizontal aperture produce no observation.
example : yawSweep 1 (1 / 10) 0 (9 / 50) 4 = none := by
  classical
  unfold yawSweep
  rw [ite_eq_right]
  norm_num [Research.Perception.YawAmbiguity.Visible]

-- A common physical rescaling doubles both depths and both camera steps.
example :
    (project 1 (-(1 / 4)) (-(9 / 50) * 4) 4, project 1 (1 / 4) (-(9 / 50) * 4) 4) =
    (project 1 (-(1 / 2)) (-(9 / 50) * 8) 8, project 1 (1 / 2) (-(9 / 50) * 8) 8) := by
  norm_num [project]

-- A nonzero negative offset gives the same order in absolute displacement.
example :
    |shift 1 0 (-(1 / 4)) (-(9 / 50) * 8) 8| <
      |shift 1 0 (-(1 / 4)) ((9 / 50) * 4) 4| := by
  apply (absolute_shift_order (f := 1) (baseline := -(1 / 4)) (firstDepth := 4)
    (secondDepth := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 ((9 / 50) * 4) (-(9 / 50) * 8)).2
  norm_num

-- The two bearings give true disparities 1/8 and 1/16. With <= 1/100
-- error per coordinate selection, their gap still exceeds 4/100.
example (nl nr fl fr : ℝ)
    (h₁ : |nl - (-(47 / 400))| ≤ 1 / 100)
    (h₂ : |nr - (-(97 / 400))| ≤ 1 / 100)
    (h₃ : |fl - 169 / 800| ≤ 1 / 100)
    (h₄ : |fr - 119 / 800| ≤ 1 / 100) : fl - fr < nl - nr :=
  measured_order h₁ h₂ h₃ h₄ (by norm_num)
