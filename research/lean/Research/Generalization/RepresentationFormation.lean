module

public import Mathlib

@[expose] public section

/-! Windowed competitive dendrites. Norms are positive, the common
input norm cancels. The inequalities exclude ties. -/
namespace Research.Generalization.RepresentationFormation

theorem winner_iff {left right normL normR inputNorm : ℝ}
    (l : 0 < normL) (r : 0 < normR) (i : 0 < inputNorm) :
    right / (inputNorm * normR) < left / (inputNorm * normL) ↔
    right * normL < left * normR := by
  rw [div_lt_div_iff₀ (mul_pos i r) (mul_pos i l)]
  rw [mul_left_comm right inputNorm, mul_left_comm left inputNorm, mul_lt_mul_iff_right₀ i]

/-- A novel orthogonal input has zero direct drive. If a trace coactivates
the old cell and recruits a positive contact, the new drive is positive.
The old input may now fall below a fixed decision threshold. -/
noncomputable def axisDrive (old novel : ℝ) : ℝ := old / Real.sqrt (old^2 + novel^2)

theorem transfer_cost {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < axisDrive b a ∧ axisDrive a b < axisDrive a 0 := by
  unfold axisDrive
  constructor
  · positivity
  · apply div_lt_div_of_pos_left ha (by positivity)
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith

theorem two_axes_budget {a b : ℝ} (ha : 0 < a) :
    axisDrive a b ^ 2 + axisDrive b a ^ 2 = 1 := by
  have pos : 0 < a^2 + b^2 := by positivity
  unfold axisDrive
  rw [add_comm (b^2), div_pow, div_pow, Real.sq_sqrt pos.le, ← add_div, div_self pos.ne']

theorem simultaneous_threshold_bound {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (old : t ≤ axisDrive a b) (new : t ≤ axisDrive b a) : 2 * t^2 ≤ 1 := by
  nlinarith [two_axes_budget (b := b) ha, pow_le_pow_left₀ ht old 2, pow_le_pow_left₀ ht new 2]

theorem collapse_on_shared_ray {x y k : ℝ} (hk : 0 < k) :
    axisDrive (k*x) (k*y) = axisDrive x y := by
  unfold axisDrive
  rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le,
      mul_div_mul_left _ _ hk.ne']

end Research.Generalization.RepresentationFormation
