import Mathlib

namespace NERVA.Token

/-- One coordinate of a diagonal memory bank. -/
def memoryStep (retention previous input : ℝ) : ℝ :=
  retention * previous + (1 - retention) * input

/-- The state stays in every closed interval containing both the prior state and the input. -/
theorem memoryStep_mem_Icc (r s x lo hi : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hs : s ∈ Set.Icc lo hi) (hx : x ∈ Set.Icc lo hi) :
    memoryStep r s x ∈ Set.Icc lo hi := by
  obtain ⟨hls, hsh⟩ := hs
  obtain ⟨hlx, hxh⟩ := hx
  have hw : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
  constructor
  · have hs' := mul_le_mul_of_nonneg_left hls hr₀
    have hx' := mul_le_mul_of_nonneg_left hlx hw
    unfold memoryStep
    linarith
  · have hs' := mul_le_mul_of_nonneg_left hsh hr₀
    have hx' := mul_le_mul_of_nonneg_left hxh hw
    unfold memoryStep
    linarith

/-- The difference between two states under identical inputs decays geometrically. -/
theorem memoryStep_fold_difference (r : ℝ) (inputs : List ℝ) (s t : ℝ) :
    inputs.foldl (memoryStep r) s - inputs.foldl (memoryStep r) t =
      r ^ inputs.length * (s - t) := by
  induction inputs generalizing s t with
  | nil => simp
  | cons x tail ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, pow_succ]
    unfold memoryStep
    ring

/-- Retention one preserves the initial state for every input sequence. -/
theorem memoryStep_fold_one (inputs : List ℝ) (s : ℝ) :
    inputs.foldl (memoryStep 1) s = s := by
  induction inputs with
  | nil => rfl
  | cons x tail ih => simpa [memoryStep] using ih

/-- Finite-window response bound for bounded input and arbitrary initial state.
With zero initial state, only the factor `1 - r ^ inputs.length` contributes. -/
theorem memoryStep_fold_abs_le (r bound : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (inputs : List ℝ) (hx : ∀ x ∈ inputs, |x| ≤ bound) (s : ℝ) :
    |inputs.foldl (memoryStep r) s| ≤ r ^ inputs.length * |s| +
      (1 - r ^ inputs.length) * bound := by
  induction inputs generalizing s with
  | nil => simp
  | cons x tail ih =>
      have htail : ∀ y ∈ tail, |y| ≤ bound :=
        fun y member => hx y (List.mem_cons_of_mem _ member)
      have hstep : |memoryStep r s x| ≤ r * |s| + (1 - r) * bound := by
        unfold memoryStep
        calc
          |r * s + (1 - r) * x| ≤ |r * s| + |(1 - r) * x| := abs_add_le _ _
          _ = r * |s| + (1 - r) * |x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hr₀, abs_of_nonneg (sub_nonneg.mpr hr₁)]
          _ ≤ r * |s| + (1 - r) * bound :=
            add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hx x (List.mem_cons_self ..))
              (sub_nonneg.mpr hr₁))
      simp only [List.foldl_cons, List.length_cons]
      calc
        _ ≤ r ^ tail.length * |memoryStep r s x| +
            (1 - r ^ tail.length) * bound := ih htail _
        _ ≤ r ^ tail.length * (r * |s| + (1 - r) * bound) +
            (1 - r ^ tail.length) * bound :=
              add_le_add (mul_le_mul_of_nonneg_left hstep (pow_nonneg hr₀ _)) (le_refl _)
        _ = _ := by rw [pow_succ]; ring

/-- The window response bound is attained from zero by a constant,
nonnegative input at the amplitude bound. -/
theorem memoryStep_fold_constant_from_zero (r x : ℝ) (n : ℕ) :
    (List.replicate n x).foldl (memoryStep r) 0 = (1 - r ^ n) * x := by
  have fixed : (List.replicate n x).foldl (memoryStep r) x = x := by
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ, List.foldl_cons]
        have step : memoryStep r x x = x := by unfold memoryStep; ring
        rw [step, ih]
  have difference := memoryStep_fold_difference r (List.replicate n x) 0 x
  rw [fixed, List.length_replicate] at difference
  linarith

end NERVA.Token
