import Token.Composition.Compression
import Token.Stability.SparseAttention

/-!
# H107 · Resting logit dispersion

The measured variables are logits after any temperature scaling. A common
shift has no effect on softmax or ranking. The regularizer penalizes only
the differences within a single vector, using the full vocabulary.
-/

namespace NERVA.Token.RestLogits

noncomputable section

variable {n : ℕ} (z : Fin (n+1) → ℝ)

def penalty : ℝ := (∑ i, (z i - blockMean z) ^ 2) / (2 * (n + 1 : ℝ))

def gradient (i : Fin (n+1)) : ℝ := (z i - blockMean z) / (n + 1 : ℝ)

theorem nonneg : 0 ≤ penalty z := by
  unfold penalty
  positivity

theorem offset (c : ℝ) : penalty (fun i => z i + c) = penalty z := by
  have shift : blockMean (fun i => z i + c) = blockMean z + c := by
    simp [blockMean, Finset.sum_add_distrib]
    field_simp
  simp [penalty, shift]

theorem zero_iff : penalty z = 0 ↔ ∃ c, ∀ i, z i = c := by
  constructor
  · intro h
    have den : (2 * (n + 1 : ℝ)) ≠ 0 := by positivity
    have zero := (div_eq_zero_iff.mp h).resolve_right den
    have each := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      sq_nonneg (z i - blockMean z)).mp zero
    exact ⟨blockMean z, fun i => sub_eq_zero.mp (sq_eq_zero_iff.mp (each i (Finset.mem_univ _)))⟩
  · rintro ⟨c, h⟩
    rw [funext h]
    simpa [penalty, blockMean] using offset (fun _ : Fin (n+1) => 0) c

/-- Differentiating the moving mean leaves no cross term because the
centered logits sum to zero. -/
theorem directional (d : Fin (n+1) → ℝ) :
    HasDerivAt (fun t => penalty (fun i => z i + t * d i)) (∑ i, gradient z i * d i) 0 := by
  have along (t : ℝ) :
      blockMean (fun i => z i + t * d i) = blockMean z + t * blockMean d := by
    rw [blockMean, Finset.sum_add_distrib, ← Finset.mul_sum, blockMean, blockMean]
    ring
  let f := fun (i : Fin (n+1)) (t : ℝ) => (z i + t * d i - (blockMean z + t * blockMean d)) ^ 2
  let g := fun i => 2 * (z i - blockMean z) * (d i - blockMean d)
  have term (i) : HasDerivAt (f i) (g i) 0 := by
    let line (a b : ℝ) := (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id' 0).mul_const b)
    simpa [f, g, Pi.pow_def] using
      ((line (z i) (d i)).sub (line (blockMean z) (blockMean d))).pow 2
  have slope : (∑ i, g i) / (2 * (n + 1 : ℝ)) = ∑ i, gradient z i * d i := by
    have split (i) : g i =
        2 * ((z i - blockMean z) * d i - (z i - blockMean z) * blockMean d) := by
      simp only [g, ← mul_sub, mul_assoc]
    simp only [split, gradient, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      blockMean_residual_sum, zero_mul, sub_zero, mul_div_mul_left _ _ (by norm_num)]
  simp only [penalty, along, ← slope]
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => term i)).div_const _

theorem coordinate (j : Fin (n+1)) :
    HasDerivAt (fun t => penalty (fun i => z i + if i = j then t else 0)) (gradient z j) 0 := by
  simpa [Pi.single_apply, mul_ite] using directional z (Pi.single j 1)

/-- Any pairwise gap in resting logits is bounded by the total penalty. -/
theorem gap_sq (i j : Fin (n+1)) (ne : i ≠ j) :
    (z i - z j) ^ 2 ≤ 4 * (n + 1 : ℝ) * penalty z := by
  have pair := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j} : Finset _)) (f := fun k => (z k - blockMean z)^2)
    (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair ne] at pair
  have two : 4 * (n + 1 : ℝ) * penalty z = 2 * ∑ k, (z k - blockMean z)^2 := by
    unfold penalty
    field_simp
    ring
  rw [two]
  nlinarith [identical_prediction_squared_loss (blockMean z) (z i) (z j)]

/-- The measured response is the difference of the stimulated and resting
logits at the same time. A sufficient gap keeps its winner after adding z. -/
theorem winner_preserved (response : Fin (n+1) → ℝ) (winner : Fin (n+1))
    {δ : ℝ} (pos : 0 < δ) (small : 4 * (n + 1 : ℝ) * penalty z < δ ^ 2)
    (gap : ∀ i, i ≠ winner → δ ≤ response winner - response i) :
    StrictTopK Finset.univ {winner} 1 (fun i => z i + response i) := by
  apply (strictTopOne_additiveBias_iff _ _ z response (Finset.mem_univ winner)).mpr
  intro i _ ne
  exact lt_of_lt_of_le (by nlinarith [gap_sq z i winner ne]) (gap i ne)

end
end NERVA.Token.RestLogits
