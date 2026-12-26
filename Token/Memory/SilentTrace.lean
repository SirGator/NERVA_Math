import Token.Memory.SynapticTrace
import Token.Stability.Contraction

/-!
# H84 · Multiplicative traces during a silent interval

Each trajectory keeps its own fixed trace. The complete activity vector
must include any variables capable of driving the next transition. There
is no autonomous bias, noise or unmodelled drive. The head sees activity
only. Persistence of a trace and decodability from activity are distinct.
-/

namespace NERVA.Token.SilentTrace

noncomputable section

variable {ι S : Type} [Fintype ι]

/-- Weight i j carries activity from j to i. The gain may depend on the
trace and on activity. The activation has no direct access to the trace. -/
structure Network (ι S : Type) where
  weight : ι → ι → ℝ
  gain : S → (ι → ℝ) → ι → ι → ℝ
  activate : ι → (ι → ℝ) → ℝ → ℝ
  zero : ∀ i, activate i 0 0 = 0

namespace Network

variable (net : Network ι S)

def input (s : S) (u h : ι → ℝ) (i : ι) :=
  (∑ j, net.weight i j * net.gain s h i j * h j) + u i

def step (s : S) (u h : ι → ℝ) := fun i => net.activate i h (net.input s u h i)

/-- Holding the current state and stimulus fixed isolates the direct
effect of a trace change on each preactivation. -/
theorem input_difference (s t : S) (u h : ι → ℝ) (i : ι) :
    net.input s u h i - net.input t u h i =
      ∑ j, net.weight i j * (net.gain s h i j - net.gain t h i j) * h j := by
  rw [input, input, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- From full rest even a common nonzero stimulus has the same first
response for every trace. The next step can already differ. -/
theorem first_response (s : S) (u : ι → ℝ) :
    net.step s u 0 = fun i => net.activate i 0 (u i) := by
  funext i
  simp [step, input]

theorem rest (s : S) (n : ℕ) : (net.step s 0)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, first_response]
    funext i
    exact net.zero i

/-- The contraction assumption concerns the activity dynamics at one
fixed trace. A trace coordinate need not decay at all. -/
theorem residual {s : S} {q : ℝ} (hq : 0 ≤ q)
    (contract : IsContraction q (net.step s 0)) (x : ι → ℝ) (n : ℕ) :
    ‖(net.step s 0)^[n] x‖ ≤ q^n * ‖x‖ := by
  simpa only [net.rest, dist_zero_right] using dist_iterate_le contract hq n x 0

end Network

/-- One recurrent edge with the static trace multiplier from H70. -/
def single (w : ℝ) : Network Unit ℝ :=
  ⟨fun _ _ => w, fun s _ _ _ => 1 + s, fun _ _ z => z, fun _ => rfl⟩

theorem single_contraction (w s : ℝ) (hs : s ∈ Set.Icc (-(9/10)) (9/10)) :
    IsContraction (|w| * (19/10)) ((single w).step s 0) := by
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have gain := synapticTrace_gain_bounds s hs
  have pos : 0 ≤ 1 + s := le_trans (by norm_num) gain.1
  have hi : |x () - y ()| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) ()
  cases i
  simp only [Pi.sub_apply, Network.step, Network.input, single, Fintype.sum_unique,
    Pi.zero_apply, add_zero, Real.norm_eq_abs]
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg pos]
  exact mul_le_mul (mul_le_mul_of_nonneg_left gain.2 (abs_nonneg w)) hi
    (abs_nonneg _) (by positivity)

/-- A constant probe can expose distinct traces on the second tick,
even when both trajectories started at zero activity. -/
theorem second_response (w s t u : ℝ) :
    ((single w).step s (fun _ => u))^[2] 0 () -
      ((single w).step t (fun _ => u))^[2] 0 () = w * u * (s - t) := by
  simp [Function.iterate_succ_apply', Network.step, Network.input, single]
  ring

/-- Fixed score difference between two classes. Bias is allowed here. -/
structure Head (ι : Type) [Fintype ι] where
  score : (ι → ℝ) → ℝ
  L : ℝ
  nonneg : 0 ≤ L
  bound : ∀ x y, |score x - score y| ≤ L * ‖x - y‖

/-- For a fixed affine logit difference, use the sum of absolute weights
against the maximum norm of the activity vector. -/
def affine (a : ι → ℝ) (b : ℝ) : Head ι where
  score x := (∑ i, a i * x i) + b
  L := ∑ i, |a i|
  nonneg := Finset.sum_nonneg fun _ _ => abs_nonneg _
  bound := by
    intro x y
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) (abs_nonneg _)

variable (net : Network ι S) (head : Head ι) {s t : S} {q : ℝ}
  (hq : 0 ≤ q) (left : IsContraction q (net.step s 0)) (right : IsContraction q (net.step t 0))

include hq left right

/-- Two different frozen traces can induce different maps. Compare each
trajectory to the common resting point, then combine the two bounds. -/
theorem score_gap (x y : ι → ℝ) (n : ℕ) :
    |head.score ((net.step s 0)^[n] x) - head.score ((net.step t 0)^[n] y)| ≤
      head.L * (q^n * (‖x‖ + ‖y‖)) := by
  refine (head.bound _ _).trans (mul_le_mul_of_nonneg_left ?_ head.nonneg)
  rw [mul_add]
  exact (norm_sub_le _ _).trans
    (add_le_add (net.residual hq left x n) (net.residual hq right y n))

/-- Requiring a margin γ on each of the two opposite decisions requires
a separation of at least 2γ in the score difference. -/
theorem no_margin (x y : ι → ℝ) (n : ℕ) (γ : ℝ)
    (small : head.L * (q^n * (‖x‖ + ‖y‖)) < 2 * γ) :
    ¬ (γ ≤ head.score ((net.step s 0)^[n] x) ∧ head.score ((net.step t 0)^[n] y) ≤ -γ) := by
  rintro ⟨a, b⟩
  have gap := (le_abs_self _).trans (score_gap net head hq left right x y n)
  linarith

/-- Above a positive required margin, opposite labels cannot both be
decoded after sufficiently many silent ticks. No claim for zero margin. -/
theorem eventually_no_margin (hq1 : q < 1) (x y : ι → ℝ) (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in Filter.atTop, ¬ (γ ≤ head.score ((net.step s 0)^[n] x) ∧
      head.score ((net.step t 0)^[n] y) ≤ -γ) := by
  have decay : Filter.Tendsto (fun n : ℕ => head.L * (q^n * (‖x‖ + ‖y‖)))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const
      (‖x‖ + ‖y‖)).const_mul head.L
  filter_upwards [decay.eventually_lt_const (show 0 < 2 * γ by positivity)] with n small
  exact no_margin net head hq left right x y n γ small

end
end NERVA.Token.SilentTrace
