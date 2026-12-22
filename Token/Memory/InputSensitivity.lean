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

open scoped BigOperators in
/-- Sharing or rounding a retention changes an isolated memory coordinate
by at most the initial-state error plus the geometrically accumulated
per-step retention error. The reference state and the common inputs
stay in the given interval. The bound also applies at unit retention. -/
theorem memoryStep_fold_retention_error_le (r q lo hi s t : ℝ)
    (hr₀ : 0 ≤ r) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (inputs : List ℝ) (bounded : ∀ x ∈ inputs, x ∈ Set.Icc lo hi)
    (initial : t ∈ Set.Icc lo hi) :
    |inputs.foldl (memoryStep r) s - inputs.foldl (memoryStep q) t| ≤
      r ^ inputs.length * |s - t| +
        (∑ i ∈ Finset.range inputs.length, r ^ i) * (|r - q| * (hi - lo)) := by
  induction inputs generalizing s t with
  | nil => simp
  | cons x tail ih =>
    have hx := bounded x (List.mem_cons_self ..)
    have reference := memoryStep_mem_Icc q t x lo hi hq₀ hq₁ initial hx
    have separation : |t - x| ≤ hi - lo :=
      abs_le.mpr ⟨by linarith [initial.1, hx.2], by linarith [initial.2, hx.1]⟩
    have step :
        |memoryStep r s x - memoryStep q t x| ≤
          r * |s - t| + |r - q| * (hi - lo) := by
      calc
        |memoryStep r s x - memoryStep q t x| =
            |r * (s - t) + (r - q) * (t - x)| := by
              congr 1
              unfold memoryStep
              ring
        _ ≤ |r * (s - t)| + |(r - q) * (t - x)| := abs_add_le _ _
        _ = r * |s - t| + |r - q| * |t - x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hr₀]
        _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left separation (abs_nonneg _))
    have tailBound : ∀ y ∈ tail, y ∈ Set.Icc lo hi :=
      fun y member => bounded y (List.mem_cons_of_mem _ member)
    simp only [List.foldl_cons, List.length_cons]
    calc
      _ ≤ r ^ tail.length * |memoryStep r s x - memoryStep q t x| +
          (∑ i ∈ Finset.range tail.length, r ^ i) * (|r - q| * (hi - lo)) :=
        ih (memoryStep r s x) (memoryStep q t x) tailBound reference
      _ ≤ r ^ tail.length * (r * |s - t| + |r - q| * (hi - lo)) +
          (∑ i ∈ Finset.range tail.length, r ^ i) * (|r - q| * (hi - lo)) :=
        add_le_add (mul_le_mul_of_nonneg_left step (pow_nonneg hr₀ _)) (le_refl _)
      _ = _ := by
        rw [Finset.sum_range_succ, pow_succ]
        ring

open scoped BigOperators in
/-- Uniform averaging followed by a convex mix with the raw coordinate
preserves the shared error bound across all scales and the raw readout. -/
theorem multiScale_readout_error_le (n : ℕ) (hn : 0 < n)
    (a b : Fin n → ℝ) (x y mix bound : ℝ) (hm₀ : 0 ≤ mix) (hm₁ : mix ≤ 1)
    (hraw : |x - y| ≤ bound) (hbank : ∀ i, |a i - b i| ≤ bound) :
    |memoryStep (1 - mix) x ((∑ i, a i) / n) -
      memoryStep (1 - mix) y ((∑ i, b i) / n)| ≤ bound := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have havg : |(∑ i, a i) / n - (∑ i, b i) / n| ≤ bound := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn']
    apply (div_le_iff₀ hn').mpr
    calc
      |∑ i, (a i - b i)| ≤ ∑ i, |a i - b i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, bound := Finset.sum_le_sum (fun i _ => hbank i)
      _ = bound * n := by simp [mul_comm]
  simpa only [List.foldl_cons, List.foldl_nil] using
    memoryStep_fold_error_le (1 - mix) bound (sub_nonneg.mpr hm₁) (by linarith)
      (.cons havg .nil) hraw

open scoped BigOperators in
/-- End-to-end bound through a diagonal bank and its mixed readout, including
the current input in both the final memory update and the raw readout. -/
theorem multiScale_sequence_error_le (n : ℕ) (hn : 0 < n)
    (r a b : Fin n → ℝ) (mix bound x y : ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i ≤ 1)
    (hm₀ : 0 ≤ mix) (hm₁ : mix ≤ 1)
    {xs ys : List ℝ} (inputs : List.Forall₂ (fun u v => |u - v| ≤ bound) xs ys)
    (hraw : |x - y| ≤ bound) (initial : ∀ i, |a i - b i| ≤ bound) :
    |memoryStep (1 - mix) x
        ((∑ i, memoryStep (r i) (xs.foldl (memoryStep (r i)) (a i)) x) / n) -
      memoryStep (1 - mix) y
        ((∑ i, memoryStep (r i) (ys.foldl (memoryStep (r i)) (b i)) y) / n)| ≤ bound := by
  apply multiScale_readout_error_le n hn _ _ x y mix bound hm₀ hm₁ hraw
  intro i
  exact memoryStep_fold_error_le (r i) bound (hr₀ i) (hr₁ i) (.cons hraw .nil)
    (memoryStep_fold_error_le (r i) bound (hr₀ i) (hr₁ i) inputs (initial i))

open scoped BigOperators in
/-- Once the raw readout and input suffix agree, the remaining readout
difference is the average of each scale's retained initial difference,
weighted by the memory mix. -/
theorem multiScale_readout_shared_suffix_difference (n : ℕ)
    (r a b : Fin n → ℝ) (mix raw : ℝ) (suffix : List ℝ) :
    memoryStep (1 - mix) raw ((∑ i, suffix.foldl (memoryStep (r i)) (a i)) / n) -
      memoryStep (1 - mix) raw ((∑ i, suffix.foldl (memoryStep (r i)) (b i)) / n) =
      (mix / n) * ∑ i, r i ^ suffix.length * (a i - b i) := by
  have total :
      (∑ i, suffix.foldl (memoryStep (r i)) (a i)) -
        (∑ i, suffix.foldl (memoryStep (r i)) (b i)) =
        ∑ i, r i ^ suffix.length * (a i - b i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      memoryStep_fold_difference (r i) suffix (a i) (b i)
  rw [← total]
  change
    (1 - mix) * raw + (1 - (1 - mix)) * ((∑ i, suffix.foldl (memoryStep (r i)) (a i)) / n) -
      ((1 - mix) * raw + (1 - (1 - mix)) *
        ((∑ i, suffix.foldl (memoryStep (r i)) (b i)) / n)) = _
  ring

end NERVA.Token
