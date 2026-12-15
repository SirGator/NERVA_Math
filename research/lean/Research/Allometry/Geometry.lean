module

public import Mathlib

@[expose] public section

/-! LR-0076. The enclosing volume scales cubically under isotropic dilation.
Only a uniform model, no presumption of observed biological exponents. -/
namespace Research.Allometry.Geometry

noncomputable def density (mass volume : ℝ) := mass / volume
noncomputable def stretch (k : ℝ) := k ^ ((1:ℝ)/3)

theorem density_ratio {n v k c : ℝ} (mass : 0 < n) (vol : 0 < v) (scale : 0 < c) :
    density (k*n) (c^3*v) / density n v = k/c^3 := by
  unfold density
  field_simp

theorem same_density_iff {n v k c : ℝ} (mass : 0 < n) (vol : 0 < v) (scale : 0 < c) :
    density (k*n) (c^3*v) = density n v ↔ k = c^3 := by
  have pos : 0 < density n v := div_pos mass vol
  rw [← div_eq_one_iff_eq pos.ne', density_ratio mass vol scale, div_eq_one_iff_eq (by positivity)]

theorem cubic_root {k : ℝ} (multiple : 0 < k) : stretch k ^ 3 = k := by
  unfold stretch
  rw [← Real.rpow_natCast, ← Real.rpow_mul multiple.le]
  norm_num

theorem constant_density {n v k : ℝ} (mass : 0 < n) (vol : 0 < v) (multiple : 0 < k) :
    density (k*n) (stretch k ^ 3*v) = density n v := by
  rw [same_density_iff (c:=stretch k) mass vol (Real.rpow_pos_of_pos multiple _), cubic_root multiple]

theorem fixed_volume {n v k : ℝ} (mass : 0 < n) (vol : 0 < v) :
    density (k*n) v / density n v = k := by
  simpa using density_ratio (k:=k) mass vol (c:=1) zero_lt_one

theorem neighborhood_preserved {distance radius c : ℝ} (scale : 0 < c) :
    c*distance ≤ c*radius ↔ distance ≤ radius :=
  mul_le_mul_iff_right₀ scale

theorem reaches_fixed_radius {distance radius c : ℝ} (scale : 0 < c) :
    c*distance ≤ radius ↔ distance ≤ radius/c := (le_div_iff₀' scale).symm

/-- End-to-end nominal transit time when each hop adds the same base
latency, at fixed conduction speed and scaled path length. -/
noncomputable def transit (hops : ℕ) (base length speed scale : ℝ) :=
  hops * base + scale * length / speed

theorem transit_sum {I : Type*} [Fintype I] (base speed c : ℝ) (length : I → ℝ) :
    ∑ i, (base + c*length i / speed) =
      transit (Fintype.card I) base (∑ i, length i) speed c := by
  simp [transit,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]

theorem deadline {h : ℕ} {base length speed c window : ℝ} (v : 0 < speed)
    (path : 0 < length) : transit h base length speed c < window ↔
      c < (window - h*base)*speed/length := by
  unfold transit
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ v, lt_div_iff₀ path]

theorem slower {h : ℕ} {base length speed c c' : ℝ} (v : 0 < speed)
    (path : 0 < length) (more : c < c') :
    transit h base length speed c < transit h base length speed c' := by
  exact add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right more path) v) _

/-- Scaling propagation speed with all distances preserves edge delays
including their integer rounding. -/
theorem scaled_speed (length speed : ℝ) {c : ℝ} (pos : 0 < c) :
    ⌈c*length/(c*speed)⌉ = ⌈length/speed⌉ := by
  rw [mul_div_mul_left _ _ pos.ne']

/-- With one integer ceiling per traversed edge and exact base delays,
total excess is less than one time unit per hop on a nonempty path. -/
theorem rounded_transit {I : Type*} [Fintype I] [Nonempty I]
    (base speed c : ℝ) (length : I → ℝ) :
    let exactTime := transit (Fintype.card I) base (∑ i, length i) speed c
    let measured := ∑ i, (base + (⌈c*length i / speed⌉ : ℝ))
    exactTime ≤ measured ∧ measured < exactTime + Fintype.card I := by
  dsimp only
  rw [← transit_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => add_le_add_right (Int.le_ceil _) _
  · have h := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
      (fun i _ => add_lt_add_right (Int.ceil_lt_add_one (c*length i / speed)) base)
    simpa [← add_assoc,Finset.sum_add_distrib] using h

end Research.Allometry.Geometry
