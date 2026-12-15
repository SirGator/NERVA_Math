module

public import Mathlib

@[expose] public section

/-! LR-0074 · NSCRD. Conditional laws for positive dimensionless ratios, distinct from empirical requirements. -/
namespace Research.Scaling.ScalingLaws

noncomputable def power (base ref exponent x : ℝ) := base * (x/ref)^exponent

theorem ratio {base ref x k : ℝ} (a : ℝ)
    (b : 0 < base) (r : 0 < ref) (p : 0 < x) (q : 0 < k) :
    power base ref a (k*x) / power base ref a x = k^a := by
  unfold power
  rw [mul_div_assoc k x ref,Real.mul_rpow q.le (div_pos p r).le]
  apply (div_eq_iff (by positivity)).mpr
  ring

theorem increasing {base ref a x y : ℝ} (b : 0 < base) (r : 0 < ref)
    (pos : 0 < a) (p : 0 < x) (lt : x < y) : power base ref a x < power base ref a y := by
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (div_pos p r).le
    (div_lt_div_of_pos_right lt r) pos) b

noncomputable def multi {ι : Type*} [Fintype ι] (a x : ι → ℝ) := ∏ i, (x i)^(a i)

theorem factors {ι : Type*} [Fintype ι] (a x k : ι → ℝ)
    (pos : ∀ i, 0 < x i) (scale : ∀ i, 0 < k i) :
    multi a (fun i => k i * x i) / multi a x = multi a k := by
  unfold multi
  simp_rw [fun i => Real.mul_rpow (scale i).le (pos i).le, Finset.prod_mul_distrib]
  exact mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (Real.rpow_pos_of_pos (pos i) (a i)).ne')

theorem rounded {x : ℝ} (positive : 0 ≤ x) :
    x ≤ (⌈x⌉₊:ℝ) ∧ (⌈x⌉₊:ℝ) < x + 1 := ⟨Nat.le_ceil _, Nat.ceil_lt_add_one positive⟩

theorem unfixed_tail (sample : Finset ℕ) (values : ℕ → ℕ) :
    ∃ f g : ℕ → ℕ, (∀ x ∈ sample, f x = values x ∧ g x = values x) ∧
      ∃ bound, ∀ x > bound, f x = 1 ∧ g x = x := by
  refine ⟨fun x => if x ∈ sample then values x else 1,
    fun x => if x ∈ sample then values x else x, fun x h => by simp [h],
    sample.sup id, fun x lt => ?_⟩
  have h : x ∉ sample := fun hx => (not_le_of_gt lt) (Finset.le_sup (f:=id) hx)
  simp [h]

end Research.Scaling.ScalingLaws
