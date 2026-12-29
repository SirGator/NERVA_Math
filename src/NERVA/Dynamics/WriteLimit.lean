module

public import NERVA.Dynamics.TraceStability
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum

/-!
# Finite-horizon trace bound for the existing logistic gate

The argument uses actual release events, not input or token boundaries.
The signed evidence may vary adversarially within [-1,1]. It need not
be independent of the current trace or of earlier neural activity.
-/

@[expose] public section
namespace NERVA.Dynamics.WriteLimit
open Real TraceStability
noncomputable section

def gain (e s : ℝ) : ℝ :=
  let q := z (1 / 1000) s
  sigmoid (-1 / 2 + 12 * |e| - 6 * |q| - 12 * e * q)

/-- Unclipped candidate after one release, including the scale 13/20. -/
def candidate (s e : ℝ) : ℝ := s + (117 / 800) * gain e s * e

/-- At fixed evidence magnitude a change of sign reopens the gate. -/
theorem reversal (e s : ℝ) (same : 0 < e * s) : gain e s < gain (-e) s := by
  have pos : 0 < e * z (1 / 1000) s := by
    unfold z
    rw [← mul_div_assoc]
    exact div_pos same (by positivity)
  simp only [gain, abs_neg, sigmoid_lt_iff]
  linarith

private theorem sigmoid_bound : sigmoid (-6) ≤ (1 : ℝ) / 400 := by
  have bound : 399 ≤ exp 6 := by
    calc
      (399 : ℝ) ≤ (2.718 : ℝ) ^ 6 := by norm_num
      _ ≤ exp 1 ^ 6 := by
        gcongr
        linarith [exp_one_gt_d9]
      _ = exp 6 := by rw [← exp_nat_mul]; norm_num
  rw [sigmoid_def, neg_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- A sufficiently occupied contact and reinforcing evidence force a
small gain without a discontinuity or extra state variable. -/
theorem reinforcing {s e : ℝ} (large : 1 / 20 ≤ |s|) (bounded : |e| ≤ 1)
    (same : 0 ≤ e * s) : gain e s ≤ 1 / 400 := by
  have occ : 50 / 51 ≤ |z (1 / 1000) s| := by
    rw [z, abs_div, abs_of_pos (show 0 < 1 / 1000 + |s| by positivity)]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have sign : 0 ≤ e * z (1 / 1000) s := by
    unfold z
    rw [← mul_div_assoc]
    exact div_nonneg same (by positivity)
  have he : |e| * |z (1 / 1000) s| = e * z (1 / 1000) s := by
    rw [← abs_mul, abs_of_nonneg sign]
  apply le_trans _ sigmoid_bound
  apply sigmoid_le
  nlinarith [mul_le_mul_of_nonneg_left occ (abs_nonneg e)]

theorem candidate_bound {s e : ℝ} (bounded : |e| ≤ 1) :
    |candidate s e| ≤ max (157 / 800) |s| + 3 / 8000 := by
  have hp : 0 ≤ gain e s := sigmoid_nonneg _
  have hu : gain e s ≤ 1 := sigmoid_le_one _
  have inc : |117 / 800 * gain e s * e| ≤ 117 / 800 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 117 / 800 * gain e s by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left bounded hp]
  have low : (157 : ℝ) / 800 ≤ max (157 / 800) |s| := le_max_left _ _
  have high : |s| ≤ max (157 / 800) |s| := le_max_right _ _
  unfold candidate
  by_cases small : |s| < 1 / 20
  · exact (abs_add_le ..).trans (by linarith)
  by_cases same : 0 ≤ e * s
  · have h := reinforcing (not_lt.mp small) bounded same
    have d : |117 / 800 * gain e s * e| ≤ 3 / 8000 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 117 / 800 * gain e s by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left bounded hp]
    exact (abs_add_le ..).trans (by linarith)
  have opposite : 117 / 800 * gain e s * e * s ≤ 0 := by
    rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge same)
  have hs := abs_le.mp high
  have hd := abs_le.mp inc
  apply abs_le.mpr
  rcases le_total 0 s with pos | neg
  · have sp : 0 < s := by rw [abs_of_nonneg pos] at small; linarith
    have := nonpos_of_mul_nonpos_left opposite sp
    constructor <;> linarith
  · have sn : s < 0 := by rw [abs_of_nonpos neg] at small; linarith
    have hn : 0 ≤ 117 / 800 * gain e s * e := by
      by_contra! h
      exact (not_lt_of_ge opposite) (mul_pos_of_neg_of_neg h sn)
    constructor <;> linarith

def budget (k : ℕ) : ℝ := 157 / 800 + k * (3 / 8000)

theorem advance {s e : ℝ} {k : ℕ} (initial : |s| ≤ budget k)
    (bounded : |e| ≤ 1) : |candidate s e| ≤ budget (k+1) := by
  have h : max (157 / 800) |s| ≤ budget k :=
    max_le (by unfold budget; simp only [le_add_iff_nonneg_right]; positivity) initial
  refine (candidate_bound bounded).trans ?_
  unfold budget at *
  push_cast
  linarith

end
end NERVA.Dynamics.WriteLimit
