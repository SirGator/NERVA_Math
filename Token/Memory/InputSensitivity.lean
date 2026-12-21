import Token.Memory.Diagonal

namespace NERVA.Token

/-- After a single changed input, equal subsequent inputs retain only a
geometrically weighted fraction of the change in each diagonal coordinate. -/
theorem memoryStep_impulse_difference (r initial x y : ℝ) (suffix : List ℝ) :
    suffix.foldl (memoryStep r) (memoryStep r initial x) -
      suffix.foldl (memoryStep r) (memoryStep r initial y) =
      r ^ suffix.length * (1 - r) * (x - y) := by
  rw [memoryStep_fold_difference]
  unfold memoryStep
  ring

/-- Equal-length input streams with uniformly bounded discrepancies preserve
the same bound on the state discrepancy when the initial states satisfy it. -/
theorem memoryStep_fold_error_le (r bound : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    {xs ys : List ℝ} (inputs : List.Forall₂ (fun x y => |x - y| ≤ bound) xs ys)
    {s t : ℝ} (initial : |s - t| ≤ bound) :
    |xs.foldl (memoryStep r) s - ys.foldl (memoryStep r) t| ≤ bound := by
  induction inputs generalizing s t with
  | nil => exact initial
  | @cons x y xs ys head _ ih =>
    apply ih
    have hw : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
    calc
      |memoryStep r s x - memoryStep r t y| =
          |r * (s - t) + (1 - r) * (x - y)| := by
            congr 1
            unfold memoryStep
            ring
      _ ≤ |r * (s - t)| + |(1 - r) * (x - y)| := abs_add_le _ _
      _ = r * |s - t| + (1 - r) * |x - y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr₀, abs_of_nonneg hw]
      _ ≤ r * bound + (1 - r) * bound :=
        add_le_add (mul_le_mul_of_nonneg_left initial hr₀) (mul_le_mul_of_nonneg_left head hw)
      _ = bound := by ring

end NERVA.Token
