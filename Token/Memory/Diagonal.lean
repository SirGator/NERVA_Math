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

end NERVA.Token
