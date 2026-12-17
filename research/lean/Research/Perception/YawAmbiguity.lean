module

public import Research.Perception.MonocularParallax

@[expose] public section

/-! Fixed-center yaw in a forward-facing pinhole chart. Coordinates are
normalized by the focal length. The tangent parameter represents a yaw
whose cosine is positive. Feature visibility and correspondence are assumed. -/
namespace Research.Perception.YawAmbiguity

open MonocularParallax

noncomputable def image (turn x : ℝ) : ℝ := (x - turn) / (1 + turn * x)

noncomputable def displacement (turn x : ℝ) : ℝ := image turn x - x

def Visible (halfWidth turn x : ℝ) : Prop :=
  0 < 1 + turn * x ∧ |x| ≤ halfWidth ∧ |image turn x| ≤ halfWidth

/-- In the admissible tangent chart, yaw displacement depends on bearing. -/
theorem displacement_eq {turn x : ℝ} (front : 0 < 1 + turn * x) :
    displacement turn x = -(turn * (1 + x ^ 2)) / (1 + turn * x) := by
  apply (eq_div_iff front.ne').2
  unfold displacement image
  rw [sub_mul, div_mul_cancel₀ _ front.ne']
  ring

/-- Removing the common positive cosine from the rotated coordinates
has no effect on their normalized projection. Axial depth cancels. -/
theorem rotated_project {depth : ℝ} (front : 0 < depth) (f turn x : ℝ) :
    project f 0 ((x - turn) * depth) ((1 + turn * x) * depth) = f * image turn x := by
  unfold project image
  rw [sub_zero, ← mul_assoc, mul_div_mul_right _ _ front.ne', mul_div_assoc]

/-- For an admissible positive yaw, each bearing also admits a positive-depth
translation explanation at a fixed positive lateral baseline. Both observed
horizontal coordinates are preserved. -/
theorem yaw_as_translation {turn x baseline : ℝ} (yaw : 0 < turn) (front : 0 < 1 + turn * x)
    (motion : 0 < baseline) :
    ∃ depth : ℝ, 0 < depth ∧ project 1 0 (x * depth) depth = x ∧
      project 1 baseline (x * depth) depth = image turn x := by
  have negative : displacement turn x < 0 := by
    rw [displacement_eq front]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos yaw (by positivity))) front
  let depth := -baseline / displacement turn x
  have positive : 0 < depth := div_pos_of_neg_of_neg (neg_neg_of_pos motion) negative
  have before : project 1 0 (x * depth) depth = x := by
    rw [project, sub_zero, one_mul, mul_div_cancel_right₀ _ positive.ne']
  have equalShift : shift 1 0 baseline (x * depth) depth = displacement turn x := by
    rw [lateral_shift, one_mul]
    dsimp only [depth]
    field_simp [motion.ne', negative.ne]
  rw [shift, zero_add, before, displacement] at equalShift
  exact ⟨depth, positive, before, sub_left_inj.mp equalShift⟩

/-- Two equal-depth points under yaw produce a 2:1 displacement ratio.
The same initial and final horizontal coordinates arise under positive
translation for depths two and one. -/
theorem mixed_speed_counterexample :
    let turn : ℝ := 11 / 60
    let baseline : ℝ := 11 / 30
    let x : ℝ := 6 / 5
    let equalDepth : ℝ := 2
    Visible (5 / 4) turn 0 ∧ Visible (5 / 4) turn x ∧
      (project 1 0 0 equalDepth, project 1 0 (x * equalDepth) equalDepth) =
        (project 1 0 0 2, project 1 0 x 1) ∧
      (project 1 0 (-turn * equalDepth) equalDepth,
       project 1 0 ((x - turn) * equalDepth) ((1 + turn * x) * equalDepth)) =
        (project 1 baseline 0 2, project 1 baseline x 1) ∧
      (displacement turn 0, displacement turn x) = (-(11 / 60), -(11 / 30)) := by
  norm_num [Visible, project, displacement, image]

end Research.Perception.YawAmbiguity
