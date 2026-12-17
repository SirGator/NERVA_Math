module

public import Mathlib

@[expose] public section

/-! A calibrated pinhole camera translates laterally without rotating.
The model compares one horizontal image coordinate of a stationary point
in front of the camera. Visibility and feature correspondence are premises. -/
namespace Research.Perception.MonocularParallax

noncomputable def project (f center x depth : ℝ) : ℝ :=
  f * (x - center) / depth

noncomputable def shift (f center baseline x depth : ℝ) : ℝ :=
  project f (center + baseline) x depth - project f center x depth

theorem lateral_shift (f center baseline x depth : ℝ) :
    shift f center baseline x depth = -(f * baseline) / depth := by
  unfold shift project
  rw [← sub_div]
  congr 1
  ring

/-- In a rightward camera move the nearer image moves farther to the left. -/
theorem depth_order {f baseline firstDepth secondDepth : ℝ} (focal : 0 < f)
    (motion : 0 < baseline) (front₁ : 0 < firstDepth) (front₂ : 0 < secondDepth)
    (center firstX secondX : ℝ) :
    shift f center baseline firstX firstDepth < shift f center baseline secondX secondDepth ↔
      firstDepth < secondDepth := by
  rw [lateral_shift, lateral_shift, neg_div, neg_div, neg_lt_neg_iff,
    div_lt_div_iff₀ front₂ front₁, mul_lt_mul_iff_right₀ (mul_pos focal motion)]

/-- The two observed coordinates must be present and refer to the same point. -/
structure VisibleMatch (f center baseline x depth : ℝ) (before after : Option ℝ) : Prop where
  inFront : 0 < depth
  before_eq : before = some (project f center x depth)
  after_eq : after = some (project f (center + baseline) x depth)

theorem matched_order {f center baseline x₁ z₁ x₂ z₂ before₁ after₁ before₂ after₂ : ℝ}
    (focal : 0 < f) (motion : 0 < baseline)
    (first : VisibleMatch f center baseline x₁ z₁ (some before₁) (some after₁))
    (second : VisibleMatch f center baseline x₂ z₂ (some before₂) (some after₂)) :
    after₁ - before₁ < after₂ - before₂ ↔ z₁ < z₂ := by
  rw [Option.some.inj first.before_eq, Option.some.inj first.after_eq,
    Option.some.inj second.before_eq, Option.some.inj second.after_eq]
  exact depth_order focal motion first.inFront second.inFront center x₁ x₂

theorem depth_from_shift {f baseline depth : ℝ} (focal : 0 < f)
    (motion : 0 < baseline) (front : 0 < depth) (center x : ℝ) :
    -(f * baseline) / shift f center baseline x depth = depth := by
  rw [lateral_shift]
  have nonzero : -(f * baseline) ≠ 0 := neg_ne_zero.mpr (mul_pos focal motion).ne'
  field_simp [front.ne', nonzero]

theorem affine_readout (f center baseline x depth gain offset : ℝ) :
    (gain * project f (center + baseline) x depth + offset) -
        (gain * project f center x depth + offset) = gain * shift f center baseline x depth := by
  unfold shift
  ring

/-- A fixed camera projects all positive scales along one ray to one coordinate. -/
theorem ray_scale (f center x depth : ℝ) {scale : ℝ} (positive : 0 < scale) :
    project f center (center + scale * (x - center)) (scale * depth) =
      project f center x depth := by
  unfold project
  rw [add_sub_cancel_left, ← mul_left_comm scale f, mul_div_mul_left _ _ positive.ne']

/-- A common rescaling of the scene and the displacement preserves both views. -/
theorem two_view_scale (f center baseline x depth : ℝ) {scale : ℝ} (positive : 0 < scale) :
    project f center (center + scale * (x - center)) (scale * depth) = project f center x depth ∧
      project f (center + scale * baseline) (center + scale * (x - center)) (scale * depth) =
        project f (center + baseline) x depth := by
  refine ⟨ray_scale f center x depth positive, ?_⟩
  unfold project
  have scaled : center + scale * (x - center) - (center + scale * baseline) =
      scale * (x - (center + baseline)) := by ring
  rw [scaled, ← mul_left_comm scale f, mul_div_mul_left _ _ positive.ne']

/-- Shift alone identifies the baseline-to-depth ratio at a known nonzero focal length. -/
theorem unknown_baseline {f : ℝ} (focal : f ≠ 0)
    (c₁ c₂ b₁ b₂ x₁ x₂ z₁ z₂ : ℝ) :
    shift f c₁ b₁ x₁ z₁ = shift f c₂ b₂ x₂ z₂ ↔ b₁ / z₁ = b₂ / z₂ := by
  rw [lateral_shift, lateral_shift, neg_div, neg_div, neg_inj, mul_div_assoc, mul_div_assoc,
    mul_right_inj' focal]

/-- Both image coordinates stay fixed while their depth order reverses. -/
theorem same_image_depth_swap :
    (project 2 0 2 2, project 2 0 6 3) = (project 2 0 4 4, project 2 0 2 1) ∧
      (2 : ℝ) < 3 ∧ (1 : ℝ) < 4 := by
  norm_num [project]

noncomputable def orthographic (gain center x _depth : ℝ) : ℝ := gain * (x - center)

theorem orthographic_shift (gain center baseline x depth : ℝ) :
    orthographic gain (center + baseline) x depth - orthographic gain center x depth =
      -(gain * baseline) := by
  unfold orthographic
  ring

end Research.Perception.MonocularParallax
