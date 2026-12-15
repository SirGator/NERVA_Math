module

public import Mathlib
public import Research.Scaling.ScalingLaws

@[expose] public section

/-! LR-0076. Fractional shares under heterogeneous development.
All arguments of powers below are dimensionless growth factors. -/
namespace Research.Allometry.RegionalGrowth

open Research.Scaling.ScalingLaws
variable {I : Type*} [Fintype I]

noncomputable def share (m : I → ℝ) (i : I) := m i / ∑ j, m j
noncomputable def meanFactor (m k : I → ℝ) := (∑ i, k i * m i) / ∑ i, m i

theorem share_gain {m k : I → ℝ} (i : I) (mass : 0 < m i)
    (start : 0 < ∑ j, m j) (finish : 0 < ∑ j, k j * m j) :
    share m i < share (fun j => k j*m j) i ↔ meanFactor m k < k i := by
  unfold share meanFactor
  rw [div_lt_div_iff₀ start finish, div_lt_iff₀ start, mul_assoc,
    mul_comm (k i), mul_assoc, mul_comm (∑ j, m j) (k i)]
  exact mul_lt_mul_iff_right₀ mass

theorem unchanged_uniform {m k : I → ℝ} (i : I) (r : ℝ) (pos : 0 < r)
    (uniform : ∀ j, k j = r) : share (fun j => k j*m j) i = share m i := by
  simp only [share,uniform,← Finset.mul_sum]
  exact mul_div_mul_left _ _ pos.ne'

theorem relative_growth {a b k : ℝ} (x y : ℝ) (ma : 0 < a) (mb : 0 < b) (s : 0 < k) :
    ((a*k^x)/(b*k^y)) / (a/b) = k^(x-y) := by
  rw [Real.rpow_sub s]
  field_simp

theorem faster_region {a b k x y : ℝ}
    (ma : 0 < a) (mb : 0 < b) (expand : 1 < k) (faster : y < x) :
    a/b < (a*k^x)/(b*k^y) := by
  have pos : 0 < k := by linarith
  rw [← one_lt_div (div_pos ma mb),relative_growth x y ma mb pos]
  exact Real.one_lt_rpow expand (sub_pos.mpr faster)

theorem compose_power {x : ℝ} (a b : ℝ) (pos : 0 < x) :
    power 1 1 b (power 1 1 a x) = power 1 1 (a*b) x := by
  simp [power,Real.rpow_mul pos.le]

end Research.Allometry.RegionalGrowth
