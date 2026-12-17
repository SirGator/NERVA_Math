module

public import Research.Perception.SymmetricParallax
public import Research.Model.Grounding

@[expose] public section

/-! Three consecutive lateral views A, B and C. Every point is stationary,
visible and correctly matched at a fixed positive depth. The displacements
are exact projected coordinates before sampling, thresholding or pooling. -/
namespace Research.Perception.StepTransfer

open MonocularParallax (shift)
open SymmetricParallax (absolute_shift absolute_shift_order)

/-- Copying the A→B magnitude is exact for B→C precisely for equal
absolute camera steps. Reversals and zero displacements are allowed. -/
theorem magnitude_transfer_iff {f depth : ℝ} (focal : 0 < f) (front : 0 < depth)
    (center x first next : ℝ) :
    |shift f center first x depth| = |shift f (center + first) next x depth| ↔
      |first| = |next| := by
  rw [absolute_shift focal front, absolute_shift focal front, div_eq_iff front.ne',
    div_mul_cancel₀ _ front.ne', mul_right_inj' focal.ne']

/-- For nonzero lateral steps, the same near/far ranking works even
when neither displacement magnitude is preserved. -/
theorem order_preserved {f z₁ z₂ first next : ℝ}
    (focal : 0 < f) (front₁ : 0 < z₁) (front₂ : 0 < z₂)
    (move₁ : first ≠ 0) (move₂ : next ≠ 0) (center x₁ x₂ : ℝ) :
    |shift f center first x₂ z₂| < |shift f center first x₁ z₁| ↔
    |shift f (center + first) next x₂ z₂| < |shift f (center + first) next x₁ z₁| := by
  rw [absolute_shift_order focal move₁ front₁ front₂,
    absolute_shift_order focal move₂ front₁ front₂]

/-- At unequal nonzero step lengths the copied predictions have the
correct strict order for two different depths, yet both sizes are wrong. -/
theorem rank_without_size {f near far first next : ℝ}
    (focal : 0 < f) (front : 0 < near) (ordered : near < far)
    (move₁ : first ≠ 0) (move₂ : next ≠ 0) (changed : |first| ≠ |next|)
    (center x y : ℝ) :
    |shift f center first y far| < |shift f center first x near| ∧
    |shift f (center + first) next y far| < |shift f (center + first) next x near| ∧
    |shift f center first x near| ≠ |shift f (center + first) next x near| ∧
    |shift f center first y far| ≠ |shift f (center + first) next y far| := by
  have distant := front.trans ordered
  have rank := (absolute_shift_order focal move₁ front distant center x y).mpr ordered
  exact ⟨rank, (order_preserved focal front distant move₁ move₂ center x y).mp rank,
    fun eq => changed ((magnitude_transfer_iff focal front center x first next).mp eq),
    fun eq => changed ((magnitude_transfer_iff focal distant center y first next).mp eq)⟩

/-- A pair of worlds with identical middle images and action copies but
opposite target ranks cannot both be correct for any reader of that key.
The hypothesis is about the complete key, including any external aperture. -/
theorem middle_action_exclusion {View Action Rank : Type}
    (middle : Bool → View) (motor : Bool → Action) (target : Bool → Rank)
    (same : middle false = middle true) (sameMotor : motor false = motor true)
    (swap : target false ≠ target true) :
    ¬ ∃ read : View × Action → Rank, ∀ i, read (middle i, motor i) = target i := by
  let _ : Nonempty Rank := ⟨target false⟩
  intro perfect
  exact swap ((Grounding.identifiable_iff (fun i => (middle i, motor i)) target).mp
    perfect false true (Prod.ext same sameMotor))

end Research.Perception.StepTransfer
