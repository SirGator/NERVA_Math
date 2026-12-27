import NERVA.Development.RelayPaths
import Token.Memory.DirectPorts

/-!
# H102 · Routed token inputs

The original path API refers to the shared theory of directed graphs.
Only the ideal linear readout below depends on token-specific assumptions.
-/

namespace NERVA.Token.RelayPaths

export NERVA.Development.RelayPaths (Edges Within reachable_iff parallel Fresh Edit
  parallel_iff no_shorter_paths no_new_reachability)

namespace Within
export NERVA.Development.RelayPaths.Within (start pad step)
end Within

namespace Edit
export NERVA.Development.RelayPaths.Edit (prune birth no_shortcut)
end Edit

/-- In the routed control, each input has a dedicated ideal unit relay with
edges to every output. A strictly positive linear fan-in can express all target
columns at once. The construction assumes static activity. -/
theorem routed_reference {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    (p : Matrix O I ℝ) (mass : ∀ i, ∑ j, p j i = 1)
    (range : ∀ j i, 0.04 ≤ p j i ∧ p j i ≤ 0.40) :
    ∃ W : Matrix O I ℝ, (∀ j i, 0 < W j i ∧ W j i < 3/8) ∧
      ∀ i, DirectPorts.probability (1/8) (W.mulVec (FixedInput.oneHot i)) = p.col i := by
  let W := Matrix.of fun j i => Real.log (50 * p j i) / 8
  have lower (j i) : 1 < 50 * p j i := by linarith [(range j i).1]
  refine ⟨W, ?_, ?_⟩
  · have upper : (20 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact lt_trans (by norm_num : (20 : ℝ) < 2.7182818283 ^ 3)
        (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide))
    intro j i
    change 0 < Real.log (50 * p j i) / 8 ∧ Real.log (50 * p j i) / 8 < 3/8
    refine ⟨div_pos (Real.log_pos (lower j i)) (by norm_num), ?_⟩
    apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 8)).mpr
    apply (Real.log_lt_iff_lt_exp (zero_lt_one.trans (lower j i))).mpr
    exact lt_of_le_of_lt (by linarith [(range j i).2]) upper
  · intro i
    rw [FixedInput.oneHot, Matrix.mulVec_single_one]
    have weight (j) : Real.exp (W.col i j / (1/8)) = 50 * p j i := by
      change Real.exp (Real.log (50 * p j i) / 8 / (1/8)) = _
      rw [show Real.log (50 * p j i) / 8 / (1/8) = Real.log (50 * p j i) by ring]
      exact Real.exp_log (zero_lt_one.trans (lower j i))
    funext j
    simp only [DirectPorts.probability, maskedSoftmax, weight, ← Finset.mul_sum, mass]
    change (50 * p j i) / (50 * 1) = p j i
    ring

end NERVA.Token.RelayPaths
