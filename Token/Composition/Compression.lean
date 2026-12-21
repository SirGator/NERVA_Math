import Token.Composition.Fusion

namespace NERVA.Token

/-- Two-coordinate block mean in the real model. -/
noncomputable def pairMean (x y : ℝ) : ℝ := (x + y) / 2

/-- Averaging a reconstructed block preserves its encoded value. -/
theorem pairMean_repeat (z : ℝ) : pairMean z z = z := by
  unfold pairMean
  ring

/-- Perturbing coordinates in opposite directions loses the perturbation. -/
theorem pairMean_loses_difference (x y d : ℝ) :
    pairMean (x + d) (y - d) = pairMean x y := by
  unfold pairMean
  ring

/-- Two distinct input pairs can share the same compressed representation. -/
theorem pairMean_not_injective : ¬ Function.Injective (fun p : ℝ × ℝ => pairMean p.1 p.2) := by
  intro injective
  have sameMean : pairMean 1 (-1) = pairMean 0 0 := by norm_num [pairMean]
  have equal : ((1, -1) : ℝ × ℝ) = (0, 0) := injective sameMean
  have impossible := congrArg Prod.fst equal
  norm_num at impossible

/-- A nonempty block of arbitrary length, including a short final block. -/
noncomputable def blockMean {n : ℕ} (row : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, row i) / (n + 1 : ℝ)

/-- The residual of mean reconstruction has zero sum. -/
theorem blockMean_residual_sum {n : ℕ} (row : Fin (n + 1) → ℝ) :
    (∑ i, (row i - blockMean row)) = 0 := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, blockMean]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h]
  ring

/-- Every within-block zero-sum perturbation is lost. -/
theorem blockMean_add_zero_sum {n : ℕ} (row perturbation : Fin (n + 1) → ℝ)
    (h : ∑ i, perturbation i = 0) :
    blockMean (fun i => row i + perturbation i) = blockMean row := by
  rw [blockMean, Finset.sum_add_distrib, h, add_zero]
  rfl

/-- Exact error decomposition for reconstructing a block by any constant.
The mean minimizes squared reconstruction error. -/
theorem blockMean_reconstruction_decomposition {n : ℕ}
    (row : Fin (n + 1) → ℝ) (constant : ℝ) :
    (∑ i, (row i - constant) ^ 2) =
      (∑ i, (row i - blockMean row) ^ 2) +
        (n + 1 : ℝ) * (blockMean row - constant) ^ 2 := by
  calc
    _ = ∑ i, ((row i - blockMean row) ^ 2 +
          (2 * (blockMean row - constant) * (row i - blockMean row) +
            (blockMean row - constant) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, blockMean_residual_sum,
        mul_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem blockMean_minimizes_reconstruction_error {n : ℕ}
    (row : Fin (n + 1) → ℝ) (constant : ℝ) :
    (∑ i, (row i - blockMean row) ^ 2) ≤ ∑ i, (row i - constant) ^ 2 := by
  rw [blockMean_reconstruction_decomposition row constant]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

/-- If each block displacement sums to zero, every deterministic readout
of the block means has the same result. This includes further key
normalization and queries against a fixed cache. Blocks may have
different positive lengths. -/
theorem blockMean_readout_collision {B A : Type} (width : B → ℕ)
    (row perturbation : (b : B) → Fin (width b + 1) → ℝ)
    (decode : (B → ℝ) → A) (h : ∀ b, ∑ i, perturbation b i = 0) :
    decode (fun b => blockMean (fun i => row b i + perturbation b i)) =
      decode (fun b => blockMean (row b)) := by
  congr 1
  funext b
  exact blockMean_add_zero_sum (row b) (perturbation b) (h b)

/-- A predictor that gives both colliding queries the same scalar must
incur at least half the squared target difference as total squared loss. -/
theorem identical_prediction_squared_loss (prediction first second : ℝ) :
    (first - second) ^ 2 / 2 ≤
      (prediction - first) ^ 2 + (prediction - second) ^ 2 := by
  nlinarith [sq_nonneg (2 * prediction - first - second)]

end NERVA.Token
