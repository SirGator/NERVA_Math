module

public import Research.Perception.RateControl
public import Research.Regulation.TemporalStability

@[expose] public section

/-! LR-0090-B. A scalar comparison for closed-loop stability. The local
response must have a uniformly negative slope relative to an attainable
operating point. This is a hypothesis, especially for binary spikes. -/
namespace Research.Perception.RateStability
open RateControl Scaling.Activity

noncomputable section

structure Band (η m M : ℝ) : Prop where
  positive : 0 < η
  feedback : 0 < m
  order : m ≤ M
  small : η * M < 2

def factor (η m M : ℝ) := max (1-η*m) (η*M-1)

/-- The coefficient may vary between samples. A response curve need
not be differentiable, and it need not depend on the threshold alone. -/
def response (m M goal ref ε x observed : ℝ) : Prop :=
  ∃ k ∈ Set.Icc m M, |observed - goal + k*(x-ref)| ≤ ε

variable {lo hi η m M goal ref ε x observed : ℝ} {θ a : ℕ → ℝ}

theorem factor_small (h : Band η m M) : factor η m M ∈ Set.Ico (0:ℝ) 1 := by
  constructor
  · have cmp := mul_le_mul_of_nonneg_left h.order h.positive.le
    linarith [show 1-η*m ≤ factor η m M from le_max_left _ _,
      show η*M-1 ≤ factor η m M from le_max_right _ _]
  · exact max_lt (by linarith [mul_pos h.positive h.feedback]) (by linarith [h.small])

theorem factor_bound {k : ℝ} (h : Band η m M) (inside : k ∈ Set.Icc m M) :
    |1-η*k| ≤ factor η m M := by
  rw [factor,abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left inside.2 h.positive.le,le_max_right (1-η*m) (η*M-1)]
  · linarith [mul_le_mul_of_nonneg_left inside.1 h.positive.le,le_max_left (1-η*m) (η*M-1)]

theorem contraction (h : Band η m M) (valid : ref ∈ Set.Icc lo hi)
    (control : response m M goal ref ε x observed) :
    |adapt lo hi η goal observed x - ref| ≤ factor η m M * |x-ref| + η*ε := by
  obtain ⟨k,inside,error⟩ := control
  have p := projection lo hi (x + η*(observed-goal)) ref
  rw [min_eq_right valid.2,max_eq_right valid.1] at p
  apply p.trans
  rw [show x+η*(observed-goal)-ref =
    (1-η*k)*(x-ref) + η*(observed-goal+k*(x-ref)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul η,abs_of_pos h.positive]
  exact add_le_add (mul_le_mul_of_nonneg_right (factor_bound h inside) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left error h.positive.le)

theorem tolerance (h : Band η m M) (valid : ref ∈ Set.Icc lo hi)
    (step : follows lo hi η goal θ a)
    (band : ∀ i, response m M goal ref ε (θ i) (a i))
    (start : |θ 0-ref| ≤ (η*ε)/(1-factor η m M)) (n : ℕ) :
    |θ n-ref| ≤ (η*ε)/(1-factor η m M) := by
  apply Research.Regulation.TemporalStability.input_tube (fun i => |θ i-ref|)
    (factor_small h) start _ n
  intro i
  rw [step]
  exact contraction h valid (band i)

theorem geometric_error (h : Band η m M) (valid : ref ∈ Set.Icc lo hi)
    (step : follows lo hi η goal θ a)
    (band : ∀ i, response m M goal ref 0 (θ i) (a i)) (n : ℕ) :
    |θ n-ref| ≤ factor η m M ^ n * |θ 0-ref| := by
  apply Research.Scaling.Feedback.geometric (fun i => |θ i-ref|) _ (factor_small h).1 _ n
  intro i
  rw [step]
  simpa using contraction h valid (band i)

theorem threshold_limit (h : Band η m M) (valid : ref ∈ Set.Icc lo hi)
    (step : follows lo hi η goal θ a)
    (band : ∀ i, response m M goal ref 0 (θ i) (a i)) :
    Filter.Tendsto θ Filter.atTop (nhds ref) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply Research.Scaling.Feedback.decay _ _ (factor_small h) (fun _ => abs_nonneg _) _
  intro i
  rw [step]
  simpa using contraction h valid (band i)

theorem activity_limit (h : Band η m M) (valid : ref ∈ Set.Icc lo hi)
    (step : follows lo hi η goal θ a)
    (band : ∀ i, response m M goal ref 0 (θ i) (a i)) :
    Filter.Tendsto a Filter.atTop (nhds goal) := by
  have lim := (tendsto_iff_norm_sub_tendsto_zero.mp (threshold_limit h valid step band)).const_mul M
  rw [mul_zero] at lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => norm_nonneg _)
  intro i
  obtain ⟨k,bound,error⟩ := band i
  have z := abs_nonpos_iff.mp error
  have residual : a i - goal = -(k*(θ i-ref)) := by linarith
  change ‖a i - goal‖ ≤ M * ‖θ i - ref‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs,residual,abs_neg,abs_mul,abs_of_pos (h.feedback.trans_le bound.1)]
  exact mul_le_mul_of_nonneg_right bound.2 (abs_nonneg _)

/-- The affine response 1−x has slope −1 and reaches the target at 1/2.
At ηM=2 it alternates between two legal thresholds without clipping. -/
theorem critical_cycle :
    let next := fun x => adapt (1/4) (3/4) 2 (1/2) (1-x) x
    next (1/4) = 3/4 ∧ next (3/4) = 1/4 ∧ next (1/2) = 1/2 := by
  norm_num [adapt,max_def,min_def]

end
end Research.Perception.RateStability
