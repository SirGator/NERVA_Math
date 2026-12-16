module

public import Mathlib

@[expose] public section

/-! LR-0087. A closed half-cone of directions. A positive threshold
rules out cancellation of the mixture, even in an arbitrary real
inner product space. The statement concerns the actual input set. -/
namespace Research.Conditioning.Mixture
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b τ : ℝ} {u v w : E}

def normalized (z : E) := ‖z‖⁻¹ • z

theorem combination (left : τ ≤ ⟪u,w⟫) (right : τ ≤ ⟪v,w⟫)
    (pa : 0 ≤ a) (pb : 0 ≤ b) :
    (a+b)*τ ≤ ⟪a • u + b • v,w⟫ := by
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left left pa) (mul_le_mul_of_nonneg_left right pb)

theorem nonzero (left : τ ≤ ⟪u,w⟫) (right : τ ≤ ⟪v,w⟫)
    (cut : 0 < τ) (pa : 0 ≤ a) (pb : 0 ≤ b) (positive : 0 < a+b) :
    a • u + b • v ≠ 0 := by
  intro cancel
  have contradiction := (mul_pos positive cut).trans_le (combination left right pa pb)
  rw [cancel,inner_zero_left] at contradiction
  exact lt_irrefl _ contradiction

theorem preserves (unitU : ‖u‖ = 1) (unitV : ‖v‖ = 1)
    (left : τ ≤ ⟪u,w⟫) (right : τ ≤ ⟪v,w⟫)
    (cut : 0 ≤ τ) (pa : 0 ≤ a) (pb : 0 ≤ b) (nz : a • u + b • v ≠ 0) :
    τ ≤ ⟪normalized (a • u + b • v),w⟫ := by
  have bound : ‖a • u + b • v‖ ≤ a+b := by
    simpa [norm_smul,unitU,unitV,Real.norm_eq_abs,abs_of_nonneg pa,abs_of_nonneg pb]
      using norm_add_le (a • u) (b • v)
  rw [normalized,real_inner_smul_left, le_inv_mul_iff₀ (norm_pos_iff.mpr nz)]
  exact (mul_le_mul_of_nonneg_right bound cut).trans (combination left right pa pb)

theorem unit {z : E} (nz : z ≠ 0) : ‖normalized z‖ = 1 := by
  simp [normalized,norm_smul,norm_ne_zero_iff.mpr nz]

/-- Every sample, including the initial field, must obey the lower
bound against this particular probe w. -/
theorem repeated (z sample : ℕ → E) (start : ‖z 0‖ = 1)
    (seen : ∀ i, ‖sample i‖ = 1) (initial : τ ≤ ⟪z 0,w⟫)
    (similar : ∀ i, τ ≤ ⟪sample i,w⟫) (cut : 0 < τ)
    (step : ∀ i, z (i+1) = normalized ((7:ℝ) • z i + (1:ℝ) • sample i)) (n : ℕ) :
    ‖z n‖ = 1 ∧ τ ≤ ⟪z n,w⟫ := by
  induction n with
  | zero => exact ⟨start,initial⟩
  | succ n ih =>
    rw [step]
    have nz := nonzero ih.2 (similar n) cut (by norm_num : (0:ℝ) ≤ 7)
      (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
    exact ⟨unit nz,preserves ih.1 (seen n) ih.2 (similar n) cut.le (by norm_num) (by norm_num) nz⟩

end
end Research.Conditioning.Mixture
