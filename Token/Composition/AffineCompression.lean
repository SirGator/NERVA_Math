import Token.Composition.Compression

namespace NERVA.Token

/-- Linear moment along the block axis. -/
def blockMoment {n : ℕ} (axis row : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, row i * axis i

/-- Least-squares slope on a centered axis with positive squared norm. -/
noncomputable def blockSlope {n : ℕ} (axis row : Fin (n + 1) → ℝ) : ℝ :=
  blockMoment axis row / blockMoment axis axis

noncomputable def blockAffineFit {n : ℕ} (axis row : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => blockMean row + blockSlope axis row * axis i

private theorem affineResidual_sum {n : ℕ} (axis row : Fin (n + 1) → ℝ)
    (centered : ∑ i, axis i = 0) :
    (∑ i, (row i - blockAffineFit axis row i)) = 0 := by
  calc
    _ = ∑ i, ((row i - blockMean row) - blockSlope axis row * axis i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold blockAffineFit
      ring
    _ = 0 := by rw [Finset.sum_sub_distrib, blockMean_residual_sum, ← Finset.mul_sum,
      centered, mul_zero, sub_zero]

private theorem affineResidual_moment {n : ℕ} (axis row : Fin (n + 1) → ℝ)
    (centered : ∑ i, axis i = 0) (energy : blockMoment axis axis ≠ 0) :
    blockMoment axis (fun i => row i - blockAffineFit axis row i) = 0 := by
  calc
    _ = ∑ i, (row i * axis i -
          (blockMean row * axis i + blockSlope axis row * (axis i * axis i))) := by
      unfold blockMoment
      apply Finset.sum_congr rfl
      intro i _
      unfold blockAffineFit
      ring
    _ = blockMoment axis row -
          (blockMean row * ∑ i, axis i) - blockSlope axis row * blockMoment axis axis := by
      simp only [blockMoment, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = 0 := by
      rw [centered, mul_zero, sub_zero, blockSlope, div_mul_cancel₀ _ energy, sub_self]

/-- The squared error of any affine reconstruction consists of
the fitting error plus its squared distance to the fitted row. -/
theorem affineCompression_error_decomposition {n : ℕ} (axis row : Fin (n + 1) → ℝ)
    (centered : ∑ i, axis i = 0) (energy : blockMoment axis axis ≠ 0)
    (intercept slope : ℝ) :
    (∑ i, (row i - (intercept + slope * axis i)) ^ 2) =
      (∑ i, (row i - blockAffineFit axis row i) ^ 2) +
      (∑ i, (blockAffineFit axis row i - (intercept + slope * axis i)) ^ 2) := by
  let residual := fun i => row i - blockAffineFit axis row i
  have hsum : ∑ i, residual i = 0 := affineResidual_sum axis row centered
  have hmoment : ∑ i, residual i * axis i = 0 := affineResidual_moment axis row centered energy
  calc
    _ = ∑ i, (residual i ^ 2 +
          (blockAffineFit axis row i - (intercept + slope * axis i)) ^ 2 +
          (2 * (blockMean row - intercept) * residual i +
           2 * (blockSlope axis row - slope) * (residual i * axis i))) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [residual, blockAffineFit]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hmoment, mul_zero, add_zero]
      rfl

/-- Among affine reconstructions, the fitted row minimizes squared error. -/
theorem affineCompression_minimizes_error {n : ℕ} (axis row : Fin (n + 1) → ℝ)
    (centered : ∑ i, axis i = 0) (energy : blockMoment axis axis ≠ 0)
    (intercept slope : ℝ) :
    (∑ i, (row i - blockAffineFit axis row i) ^ 2) ≤
      ∑ i, (row i - (intercept + slope * axis i)) ^ 2 := by
  rw [affineCompression_error_decomposition axis row centered energy intercept slope]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The coefficient pair discards perturbations with both zero sum
and zero moment. Any deterministic downstream use therefore sees
identical coefficients under these perturbations. -/
theorem affineCompression_loses_zero_moments {n : ℕ}
    (axis row perturbation : Fin (n + 1) → ℝ)
    (hsum : ∑ i, perturbation i = 0) (hmoment : blockMoment axis perturbation = 0) :
    (blockMean (fun i => row i + perturbation i),
      blockSlope axis (fun i => row i + perturbation i)) =
    (blockMean row, blockSlope axis row) := by
  rw [blockMean_add_zero_sum row perturbation hsum]
  have hs : blockMoment axis (fun i => row i + perturbation i) =
      blockMoment axis row + blockMoment axis perturbation := by
    simp only [blockMoment, add_mul, Finset.sum_add_distrib]
  simp [blockSlope, hs, hmoment]

/-- The equally spaced axis of the Rust codec. It is zero on a
singleton and spans [-1, 1] otherwise. -/
noncomputable def centeredBlockAxis {n : ℕ} (i : Fin (n + 1)) : ℝ :=
  (2 * (i.val : ℝ) - (n : ℝ)) / max (n : ℝ) 1

theorem centeredBlockAxis_sum (n : ℕ) :
    (∑ i : Fin (n + 1), centeredBlockAxis i) = 0 := by
  have reversed (i : Fin (n + 1)) : centeredBlockAxis i.rev = -centeredBlockAxis i := by
    have h : i.val + 1 ≤ n + 1 := i.isLt
    simp only [centeredBlockAxis, Fin.val_rev, Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    rw [← neg_div]
    congr 1
    ring
  have h := Equiv.sum_comp Fin.revPerm (centeredBlockAxis (n := n))
  simp only [Fin.revPerm_apply, reversed, Finset.sum_neg_distrib] at h
  linarith

theorem centeredBlockAxis_energy_pos (n : ℕ) (hn : 0 < n) :
    0 < blockMoment (centeredBlockAxis (n := n)) centeredBlockAxis := by
  have hfirst : centeredBlockAxis (0 : Fin (n + 1)) = -1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp [centeredBlockAxis, max_eq_left hn', (show (n : ℝ) ≠ 0 by positivity)]
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : Fin (n + 1) => centeredBlockAxis i * centeredBlockAxis i)
    (fun i _ => mul_self_nonneg (centeredBlockAxis i))
    (Finset.mem_univ (0 : Fin (n + 1)))
  change centeredBlockAxis (0 : Fin (n + 1)) * centeredBlockAxis 0 ≤
    blockMoment (centeredBlockAxis (n := n)) centeredBlockAxis at h
  rw [hfirst] at h
  linarith

private theorem real_sum_index (m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private theorem real_sum_index_sq (m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℝ) ^ 2) =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- Closed form of the squared axis norm, matching the runtime divisor
for blocks of length `n + 1` greater than one. -/
theorem centeredBlockAxis_energy (n : ℕ) (hn : 0 < n) :
    blockMoment (centeredBlockAxis (n := n)) centeredBlockAxis =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) / (3 * (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc
    _ = (∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) - (n : ℝ)) ^ 2) / (n : ℝ) ^ 2 := by
      simp only [blockMoment, centeredBlockAxis, max_eq_left hn', ← sq, div_pow]
      rw [← Finset.sum_div]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun i => (2 * (i : ℝ) - (n : ℝ)) ^ 2) (n + 1)
    _ = _ := by
      have hexpand :
          (∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) - (n : ℝ)) ^ 2) =
          ∑ i ∈ Finset.range (n + 1),
            (4 * (i : ℝ) ^ 2 - 4 * (n : ℝ) * (i : ℝ) + (n : ℝ) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, real_sum_index_sq, real_sum_index]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hn0]
      ring

/-- The equally spaced codec axis gives the optimal affine reconstruction
for every nonsingleton block. -/
theorem centeredBlockAffine_minimizes_error {n : ℕ} (hn : 0 < n)
    (row : Fin (n + 1) → ℝ) (intercept slope : ℝ) :
    (∑ i, (row i - blockAffineFit centeredBlockAxis row i) ^ 2) ≤
      ∑ i, (row i - (intercept + slope * centeredBlockAxis i)) ^ 2 :=
  affineCompression_minimizes_error centeredBlockAxis row (centeredBlockAxis_sum n)
    (centeredBlockAxis_energy_pos n hn).ne' intercept slope

end NERVA.Token
