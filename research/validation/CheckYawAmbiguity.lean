import Research.Perception.YawAmbiguity

open Research.Perception.MonocularParallax
open Research.Perception.YawAmbiguity

-- A narrower chart already distinguishes eccentricities at equal depth.
example :
    Visible (3 / 5) (1 / 10) 0 ∧ Visible (3 / 5) (1 / 10) (1 / 2) ∧
      (displacement (1 / 10) 0, displacement (1 / 10) (1 / 2)) =
        (-(1 / 10), -(5 / 42)) := by
  norm_num [Visible, displacement, image]

-- At the same bearing, scaling depth leaves the projected rotated ray fixed.
example :
    project 1 0 (((1 / 2) - (1 / 10)) * 2) ((1 + (1 / 10) * (1 / 2)) * 2) =
      project 1 0 (((1 / 2) - (1 / 10)) * 7) ((1 + (1 / 10) * (1 / 2)) * 7) := by
  norm_num [project]

-- A direction with zero forward denominator lies outside the chart.
example : ¬ Visible 2 1 (-1) := by
  norm_num [Visible]

-- Larger displacement can mark an eccentric point at the same actual depth.
example : |displacement (11 / 60) (6 / 5)| = 2 * |displacement (11 / 60) 0| := by
  norm_num [displacement, image]
