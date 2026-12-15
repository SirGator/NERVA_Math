module

public import Mathlib

@[expose] public section

/-! LR-0072. A finite cover by overlapping compact fields in three dimensions.
Access is sampled before any competition for the selected stock. -/
namespace Research.Tissue.DevelopmentField
noncomputable section

abbrev Place := Fin 3 → ℝ

structure Source where
  center : Place
  radius : ℝ
  positive : 0 < radius

def squared (x y : Place) : ℝ := ∑ d, (x d - y d) ^ 2

def kernel (s : Source) (x : Place) : ℝ :=
  max 0 (1 - squared x s.center / s.radius ^ 2)

variable {I : Type*} [Fintype I] (sources : I → Source)

def total (x : Place) : ℝ := ∑ i, kernel (sources i) x

def access (i : I) (x : Place) : ℝ :=
  kernel (sources i) x / max 1 (total sources x)

theorem kernel_continuous (s : Source) : Continuous (kernel s) := by
  unfold kernel squared
  fun_prop

theorem denom_positive (x : Place) : 0 < max 1 (total sources x) :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- No discontinuity even where the last source disappears. -/
theorem access_continuous (i : I) : Continuous (access sources i) := by
  apply (kernel_continuous (sources i)).div
  · apply continuous_const.max
    exact continuous_finsetSum _ (fun j _ => kernel_continuous (sources j))
  · exact fun x => (denom_positive sources x).ne'

theorem access_nonneg (i : I) (x : Place) : 0 ≤ access sources i x :=
  div_nonneg (le_max_left _ _) (denom_positive sources x).le

theorem access_iff (i : I) (x : Place) :
    0 < access sources i x ↔ squared x (sources i).center < (sources i).radius ^ 2 := by
  have hr := pow_pos (sources i).positive 2
  unfold access kernel
  rw [lt_div_iff₀ (denom_positive sources x), zero_mul, lt_max_iff,
      lt_self_iff_false, false_or, sub_pos, div_lt_iff₀ hr, one_mul]

theorem total_access (x : Place) :
    ∑ i, access sources i x = min 1 (total sources x) := by
  unfold access
  rw [← Finset.sum_div]
  change total sources x / _ = _
  rcases le_total (total sources x) 1 with h | h
  · rw [max_eq_left h, min_eq_right h, div_one]
  · rw [max_eq_right h, min_eq_left h, div_self (by linarith : total sources x ≠ 0)]

theorem full_coverage_iff (x : Place) :
    ∑ i, access sources i x = 1 ↔ 1 ≤ total sources x := by
  rw [total_access, min_eq_left_iff]

/-- Access varies with location, yet its influence on expected availability
disappears if all sources can serve a request and the field is saturated. -/
def served (free : I → ℝ) (x : Place) : ℝ :=
  ∑ i, access sources i x * free i

theorem equal_service (x : Place) (h : 1 ≤ total sources x) (q : ℝ) :
    served sources (fun _ => q) x = q := by
  unfold served
  rw [← Finset.sum_mul, (full_coverage_iff sources x).mpr h, one_mul]

/-- For two fully covering sources, their difference in conditional service
and the spatial bias jointly determine the effect of exchanging locations. -/
theorem exchange_gain (p q a b : ℝ) :
    (p*a + (1-p)*b) - (q*a + (1-q)*b) = (p-q)*(a-b) := by ring

theorem gradient_iff {p q a b : ℝ} (h : q < p) :
    q*a + (1-q)*b < p*a + (1-p)*b ↔ b < a := by
  rw [← sub_pos, exchange_gain, mul_pos_iff_of_pos_left (sub_pos.mpr h), sub_pos]

/-- Two radius-10 kernels centred at x = ±3 jointly cover the entire
8 × 8 × 8 preparation, including between its lattice points. -/
theorem cube_coverage {x y z : ℝ}
    (hx : |x| ≤ 7/2) (hy : |y| ≤ 7/2) (hz : |z| ≤ 7/2) :
    1 ≤ max 0 (1 - ((x+3)^2 + y^2 + z^2)/100) +
        max 0 (1 - ((x-3)^2 + y^2 + z^2)/100) := by
  have bound (u : ℝ) (h : |u| ≤ 7/2) : u^2 ≤ (7/2 : ℝ)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg u) h 2
  apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
  nlinarith [bound x hx, bound y hy, bound z hz]

end
end Research.Tissue.DevelopmentField
