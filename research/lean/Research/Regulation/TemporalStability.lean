module

public import Research.Temporal.Integration
public import Research.Scaling.Feedback

@[expose] public section

/-! LR-0079. Reduced comparison models for heterogeneous time constants.
No contraction of the threshold-and-reset dynamics is assumed. -/
namespace Research.Regulation.TemporalStability

open Temporal.Integration

theorem common_clock (a b gap tau : ℝ) {scale : ℝ} (pos : 0 < scale) :
    potential a b (scale*gap) (scale*tau) = potential a b gap tau := by
  unfold potential
  rw [← mul_neg, mul_div_mul_left _ _ pos.ne']

theorem discriminative_band {a b θ τ near far : ℝ}
    (first : 0 < a) (sub : b < θ) (pos : 0 < τ) :
    (θ ≤ potential a b near τ ∧ potential a b far τ < θ) ↔
      -τ * Real.log ((θ-b)/a) ∈ Set.Ico near far := by
  rw [integration_radius first sub pos, ← not_le, integration_radius first sub pos, not_le]
  rfl

/-- Ratio i is elapsed time divided by the positive time constant
for that interval. No currents or reset between the two endpoints. -/
theorem accumulated_leak (ratio v : ℕ → ℝ)
    (update : ∀ i, v (i+1) = v i * Real.exp (-(ratio i))) (n : ℕ) :
    v n = v 0 * Real.exp (-(∑ i ∈ Finset.range n, ratio i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [update,ih,Finset.sum_range_succ,neg_add,Real.exp_add,mul_assoc]

/-- Difference between matched trials, measured before any spike. -/
theorem feedback_decay (d : ℕ → ℝ) (leak gain : ℕ → ℝ) {q : ℝ}
    (small : q ∈ Set.Ico (0:ℝ) 1) (nonneg : ∀ i, 0 ≤ d i)
    (bounded : ∀ i, leak i + gain i ≤ q)
    (step : ∀ i, d (i+1) ≤ leak i * d i + gain i * d i) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  apply Scaling.Feedback.decay d q small nonneg
  intro i
  apply (step i).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (bounded i) (nonneg i)

theorem input_tube (d : ℕ → ℝ) {q δ : ℝ} (small : q ∈ Set.Ico (0:ℝ) 1)
    (start : d 0 ≤ δ/(1-q)) (step : ∀ i, d (i+1) ≤ q * d i + δ) (n : ℕ) :
    d n ≤ δ/(1-q) := by
  have pos : 0 < 1-q := sub_pos.mpr small.2
  induction n with
  | zero => exact start
  | succ n ih =>
    apply (step n).trans
    apply (add_le_add_left (mul_le_mul_of_nonneg_left ih small.1) δ).trans
    field_simp
    linarith

theorem small_voltage_large_spike {ε : ℝ} (pos : 0 < ε) :
    ∃ x y : ℝ, |x-y| < ε ∧ x < 1 ∧ 1 ≤ y :=
  ⟨1-ε/2,1,by rw [abs_lt]; constructor <;> linarith, by linarith, le_rfl⟩

end Research.Regulation.TemporalStability
