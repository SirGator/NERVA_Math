module

public import Mathlib
public import Research.Scaling.Feedback

@[expose] public section

/-! LR-0076. External constraints and a separately defined iteration.
A consistent reference by itself imposes no dynamics on cells. -/
namespace Research.Allometry.Relations

open Research.Scaling.Feedback

/-- Two regional lower and upper limits under an exact total. -/
theorem split_feasible (loA hiA loB hiB total : ℝ) :
    (∃ x y, x ∈ Set.Icc loA hiA ∧ y ∈ Set.Icc loB hiB ∧ x+y=total) ↔
      loA ≤ hiA ∧ loB ≤ hiB ∧ loA+loB ≤ total ∧ total ≤ hiA+hiB := by
  constructor
  · rintro ⟨x,y,⟨a,b⟩,⟨c,d⟩,e⟩
    exact ⟨a.trans b,c.trans d,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨max loA (total-hiB), total-max loA (total-hiB),
      ⟨le_max_left _ _,max_le a (by linarith)⟩, ⟨?_,?_⟩, by ring⟩
    · have h : max loA (total-hiB) ≤ total-loB := max_le (by linarith) (by linarith)
      linarith
    · linarith [le_max_right loA (total-hiB)]

/-- A round trip through two normalized positive power laws has affine
form in log coordinates with slope equal to the product of exponents. -/
noncomputable def step (c q x : ℝ) := c+q*x

theorem log_roundtrip {a b x : ℝ} (u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    Real.log (b*(a*x^u)^v) =
      step (Real.log b + v*Real.log a) (v*u) (Real.log x) := by
  have hp := mul_pos ha (Real.rpow_pos_of_pos hx u)
  rw [Real.log_mul hb.ne' (Real.rpow_pos_of_pos hp v).ne',Real.log_rpow hp,
    Real.log_mul ha.ne' (Real.rpow_pos_of_pos hx u).ne',Real.log_rpow hx]
  unfold step
  ring

theorem unique_if_nonunit (c q x : ℝ) (different : q ≠ 1) :
    step c q x = x ↔ x = c/(1-q) := by
  unfold step
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm different))]
  constructor <;> intro eq <;> linarith

theorem unit_consistency (c : ℝ) : (∃ x, step c 1 x = x) ↔ c = 0 := by
  unfold step
  constructor
  · rintro ⟨x,h⟩
    linarith
  · intro h
    exact ⟨0, by simp [h]⟩

theorem iteration_converges {x : ℕ → ℝ} {a c q : ℝ}
    (fixed : step c q a = a) (rule : ∀ i, x (i+1) = step c q (x i)) (small : |q| < 1) :
    Filter.Tendsto (fun n => |x n-a|) Filter.atTop (nhds 0) := by
  refine decay _ |q| ⟨abs_nonneg _,small⟩ (fun _ => abs_nonneg _) ?_
  intro n
  rw [rule]
  have eq : step c q (x n) - a = q * (x n - a) := by
    unfold step at *
    nlinarith
  rw [eq,abs_mul]

theorem feasible_oscillation : step 0 (-1) 0 = 0 ∧ step 0 (-1) 1 = -1 ∧ step 0 (-1) (-1) = 1 := by
  norm_num [step]

theorem positive_fixed {a b x u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (different : v*u ≠ 1) : b*(a*x^u)^v = x ↔
      x = Real.exp ((Real.log b + v*Real.log a)/(1-v*u)) := by
  have pos := mul_pos hb (Real.rpow_pos_of_pos (mul_pos ha (Real.rpow_pos_of_pos hx u)) v)
  rw [← Real.log_injOn_pos.eq_iff (show b*(a*x^u)^v ∈ Set.Ioi 0 from pos)
      (show x ∈ Set.Ioi 0 from hx), log_roundtrip u v ha hb hx,
    unique_if_nonunit _ _ _ different, ← Real.exp_injective.eq_iff, Real.exp_log hx]

end Research.Allometry.Relations
