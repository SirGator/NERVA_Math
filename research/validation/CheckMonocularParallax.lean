import Research.Perception.MonocularParallax

open Research.Perception.MonocularParallax

-- A 20 cm lateral shift with 120 px focal length gives 12 px at 2 m.
example : shift 120 3 (1 / 5) (-2) 2 = -12 ∧ -(120 * (1 / 5)) / (-12) = (2 : ℝ) := by
  norm_num [shift, project]

-- Static image point coordinates agree, while moving separates either depth order.
example :
    (project 2 0 2 2, project 2 0 6 3) = (project 2 0 4 4, project 2 0 2 1) ∧
      shift 2 0 1 2 2 < shift 2 0 1 6 3 ∧ shift 2 0 1 2 1 < shift 2 0 1 4 4 := by
  refine ⟨same_image_depth_swap.1, ?_⟩
  norm_num [shift, project]

-- Rescaling both world and baseline by three preserves the image pair.
example : (project 4 0 2 4, project 4 1 2 4) =
    (project 4 0 6 12, project 4 3 6 12) := by
  norm_num [project]

-- Orthographic motion shifts both depths by the same amount.
example : orthographic 3 4 8 2 - orthographic 3 2 8 2 =
    orthographic 3 4 1 5 - orthographic 3 2 1 5 := by
  norm_num [orthographic]

example : ¬ VisibleMatch 80 1 1 4 2 (some 120) none := by
  intro hidden
  cases hidden.after_eq

example :
    (3 : ℝ) - 6 < 6 - 8 ↔ (2 : ℝ) < 3 := by
  apply matched_order (f := 6) (center := 0) (baseline := 1) (x₁ := 2) (x₂ := 4)
    (by norm_num) (by norm_num)
  · constructor <;> norm_num [project]
  · constructor <;> norm_num [project]

-- Tracking a different point in the second view can reverse the displacement sign.
example : 0 < project 120 1 3 2 - project 120 0 1 2 ∧ shift 120 0 1 1 2 < 0 := by
  norm_num [shift, project]
