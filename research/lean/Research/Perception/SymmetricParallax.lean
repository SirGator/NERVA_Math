module

public import Research.Perception.YawAmbiguity

@[expose] public section

/-! Sidewise pinhole parallax in either direction and paired yaw controls.
A point is stationary and correctly matched across visible frames. A horizontal
coordinate is measured in units of focal length when the focal length is one. -/
namespace Research.Perception.SymmetricParallax

open MonocularParallax

theorem absolute_shift {f depth : ℝ} (focal : 0 < f) (front : 0 < depth)
    (center baseline x : ℝ) :
    |shift f center baseline x depth| = f * |baseline| / depth := by
  rw [lateral_shift, abs_div, abs_neg, abs_mul, abs_of_pos focal, abs_of_pos front]

/-- Either nonzero translation has the same magnitude criterion for depth order. -/
theorem absolute_shift_order {f baseline firstDepth secondDepth : ℝ} (focal : 0 < f)
    (moved : baseline ≠ 0) (front₁ : 0 < firstDepth) (front₂ : 0 < secondDepth)
    (center firstX secondX : ℝ) :
    |shift f center baseline secondX secondDepth| <
      |shift f center baseline firstX firstDepth| ↔ firstDepth < secondDepth := by
  rw [absolute_shift focal front₂, absolute_shift focal front₁,
    div_lt_div_iff₀ front₂ front₁, mul_lt_mul_iff_right₀ (mul_pos focal (abs_pos.mpr moved))]

theorem opposite_shifts (f center baseline x depth : ℝ) :
    shift f center (-baseline) x depth = -shift f center baseline x depth := by
  simp only [lateral_shift, mul_neg, neg_neg, neg_div]

theorem zero_shift (f center x depth : ℝ) : shift f center 0 x depth = 0 := by
  simp [lateral_shift]

/-- Disparity between the left and right cameras; their separation is twice
the signed offset from the middle camera. -/
noncomputable def symmetricDisparity (f center halfBaseline x depth : ℝ) : ℝ :=
  project f (center - halfBaseline) x depth - project f (center + halfBaseline) x depth

theorem symmetricDisparity_eq (f center halfBaseline x depth : ℝ) :
    symmetricDisparity f center halfBaseline x depth = 2 * f * halfBaseline / depth := by
  unfold symmetricDisparity project
  rw [← sub_div]
  congr 1
  ring

theorem symmetric_order {f halfBaseline firstDepth secondDepth : ℝ} (focal : 0 < f)
    (moved : 0 < halfBaseline) (front₁ : 0 < firstDepth) (front₂ : 0 < secondDepth)
    (center firstX secondX : ℝ) :
    symmetricDisparity f center halfBaseline secondX secondDepth <
      symmetricDisparity f center halfBaseline firstX firstDepth ↔ firstDepth < secondDepth := by
  rw [symmetricDisparity_eq, symmetricDisparity_eq, div_lt_div_iff₀ front₂ front₁,
    mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * f * halfBaseline)]

/-- The disparity ratio fixes relative axial depth even without knowing the
common nonzero baseline or the common focal length. -/
theorem relative_depth {f halfBaseline firstDepth secondDepth : ℝ} (focal : 0 < f)
    (moved : halfBaseline ≠ 0) (front₁ : 0 < firstDepth) (front₂ : 0 < secondDepth)
    (center firstX secondX : ℝ) :
    symmetricDisparity f center halfBaseline firstX firstDepth /
      symmetricDisparity f center halfBaseline secondX secondDepth = secondDepth / firstDepth := by
  rw [symmetricDisparity_eq, symmetricDisparity_eq]
  have nonzero : 2 * f * halfBaseline ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) focal.ne') moved
  field_simp [front₁.ne', front₂.ne', nonzero]

/-- The same positive rescaling preserves each of the two outer views, not
just their difference. Axial depth requires an independent length scale. -/
theorem symmetric_views_scale (f center halfBaseline x depth : ℝ) {scale : ℝ}
    (positive : 0 < scale) :
    (project f (center - scale * halfBaseline) (center + scale * (x - center)) (scale * depth),
      project f (center + scale * halfBaseline) (center + scale * (x - center)) (scale * depth)) =
    (project f (center - halfBaseline) x depth, project f (center + halfBaseline) x depth) := by
  have left := (two_view_scale f center (-halfBaseline) x depth positive).2
  have right := (two_view_scale f center halfBaseline x depth positive).2
  simpa [sub_eq_add_neg, mul_neg] using congrArg₂ Prod.mk left right

/-- A fixed camera sees the same horizontal coordinate at all positive depths
along a given bearing. -/
theorem stationary_bearing {depth : ℝ} (front : 0 < depth) (f bearing : ℝ) :
    project f 0 (bearing * depth) depth = f * bearing := by
  rw [project, sub_zero, ← mul_assoc, mul_div_cancel_right₀ _ front.ne']

/-- Middle, negative yaw and positive yaw at one fixed optical center.
The output is present only for a point in the admitted horizontal aperture
before and after both motions. -/
noncomputable def yawSweep (f halfWidth turn bearing depth : ℝ) :
    Option (ℝ × ℝ × ℝ) := by
  classical
  exact if 0 < depth ∧ YawAmbiguity.Visible halfWidth (-turn) bearing ∧
    YawAmbiguity.Visible halfWidth turn bearing then
    some (project f 0 (bearing * depth) depth,
      project f 0 ((bearing - (-turn)) * depth) ((1 + (-turn) * bearing) * depth),
      project f 0 ((bearing - turn) * depth) ((1 + turn * bearing) * depth))
  else none

theorem yawSweep_visible {halfWidth turn bearing depth : ℝ} (front : 0 < depth)
    (left : YawAmbiguity.Visible halfWidth (-turn) bearing)
    (right : YawAmbiguity.Visible halfWidth turn bearing) (f : ℝ) :
    yawSweep f halfWidth turn bearing depth =
      some (f * bearing, f * YawAmbiguity.image (-turn) bearing, f * YawAmbiguity.image turn bearing) := by
  unfold yawSweep
  rw [ite_eq_left ⟨front, left, right⟩, stationary_bearing front,
    YawAmbiguity.rotated_project front, YawAmbiguity.rotated_project front]

/-- Even both signed yaw commands permit independent depth changes along
each bearing if the points stay visible. -/
theorem yawSweep_depth_independent {halfWidth turn bearing firstDepth secondDepth : ℝ}
    (front₁ : 0 < firstDepth) (front₂ : 0 < secondDepth)
    (left : YawAmbiguity.Visible halfWidth (-turn) bearing)
    (right : YawAmbiguity.Visible halfWidth turn bearing) (f : ℝ) :
    yawSweep f halfWidth turn bearing firstDepth = yawSweep f halfWidth turn bearing secondDepth := by
  rw [yawSweep_visible front₁ left right, yawSweep_visible front₂ left right]

/-- At fixed camera center, the two opposite yaw views give the same
horizontal disparity at mirror-symmetric bearings. Valid observations
still require either bearing to lie in both yaw charts. -/
theorem yaw_mirror_disparity (turn bearing : ℝ) :
    YawAmbiguity.image (-turn) (-bearing) - YawAmbiguity.image turn (-bearing) =
      YawAmbiguity.image (-turn) bearing - YawAmbiguity.image turn bearing := by
  have reflect (t x : ℝ) :
      YawAmbiguity.image (-t) (-x) = -YawAmbiguity.image t x := by
    unfold YawAmbiguity.image
    rw [show -x - -t = -(x - t) by ring, neg_mul_neg, neg_div]
  rw [reflect]
  have right : YawAmbiguity.image turn (-bearing) =
      -YawAmbiguity.image (-turn) bearing := by
    simpa only [neg_neg] using reflect (-turn) bearing
  rw [right]
  ring

/-- Worst-case error budget for a disparity computed from two image coordinates. -/
theorem disparity_error {trueLeft trueRight observedLeft observedRight tolerance : ℝ}
    (left : |observedLeft - trueLeft| ≤ tolerance)
    (right : |observedRight - trueRight| ≤ tolerance) :
    |(observedLeft - observedRight) - (trueLeft - trueRight)| ≤ 2 * tolerance := by
  calc
    |(observedLeft - observedRight) - (trueLeft - trueRight)| =
        |(observedLeft - trueLeft) - (observedRight - trueRight)| := by
      congr 1
      ring
    _ ≤ |observedLeft - trueLeft| + |observedRight - trueRight| := abs_sub _ _
    _ ≤ 2 * tolerance := by linarith

/-- For four noisy coordinate picks, the two disparities preserve their
ordering if the exact gap exceeds four times the individual error bound. -/
theorem measured_order {leftNear rightNear leftFar rightFar
    observedLeftNear observedRightNear observedLeftFar observedRightFar tolerance : ℝ}
    (nearLeft : |observedLeftNear - leftNear| ≤ tolerance)
    (nearRight : |observedRightNear - rightNear| ≤ tolerance)
    (farLeft : |observedLeftFar - leftFar| ≤ tolerance)
    (farRight : |observedRightFar - rightFar| ≤ tolerance)
    (gap : 4 * tolerance < (leftNear - rightNear) - (leftFar - rightFar)) :
    observedLeftFar - observedRightFar < observedLeftNear - observedRightNear := by
  have nearError := (abs_le.mp (disparity_error nearLeft nearRight)).1
  have farError := (abs_le.mp (disparity_error farLeft farRight)).2
  linarith

end Research.Perception.SymmetricParallax
