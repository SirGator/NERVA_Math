module

public import Research.Scaling.Activity

@[expose] public section

/-! LR-0090-B. The clipped proportional controller from LR-0074. Each
measurement belongs to a completed local observation window. The changed
threshold applies to the next window. Activity and target share one unit. -/

namespace Research.Perception.RateControl
open Scaling.Activity

noncomputable section

def follows (lo hi η goal : ℝ) (θ activity : ℕ → ℝ) : Prop :=
  ∀ n, θ (n+1) = adapt lo hi η goal (activity n) (θ n)

variable {lo hi η goal seen x y : ℝ} {θ activity : ℕ → ℝ}

theorem projection (lo hi x y : ℝ) :
    |max lo (min hi x) - max lo (min hi y)| ≤ |x-y| := by
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  refine max_le (by simp) ?_
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

theorem bounded (initial : θ 0 ∈ Set.Icc lo hi)
    (step : follows lo hi η goal θ activity) (n : ℕ) : θ n ∈ Set.Icc lo hi := by
  cases n with
  | zero => exact initial
  | succ n =>
    rw [step]
    exact threshold_interval _ _ _ _ _ _ (initial.1.trans initial.2)

theorem step_bound (inside : x ∈ Set.Icc lo hi) (pos : 0 ≤ η) :
    |adapt lo hi η goal seen x - x| ≤ η * |seen-goal| := by
  have h := projection lo hi (x+η*(seen-goal)) x
  rw [min_eq_right inside.2,max_eq_right inside.1,add_sub_cancel_left,abs_mul,abs_of_nonneg pos] at h
  exact h

theorem unit_step (inside : x ∈ Set.Icc lo hi) (pos : 0 ≤ η)
    (measured : seen ∈ Set.Icc (0:ℝ) 1) :
    |adapt lo hi η goal seen x - x| ≤ η * max goal (1-goal) := by
  refine (step_bound inside pos).trans (mul_le_mul_of_nonneg_left ?_ pos)
  rw [abs_le]
  constructor
  · linarith [le_max_left goal (1-goal),measured.1]
  · linarith [le_max_right goal (1-goal),measured.2]

theorem fixed_iff (inside : x ∈ Set.Icc lo hi) (positive : 0 < η) :
    adapt lo hi η goal seen x = x ↔
      seen = goal ∨ seen < goal ∧ x = lo ∨ goal < seen ∧ x = hi := by
  rcases inside with ⟨floor,cap⟩
  rcases lt_trichotomy seen goal with cold|ok|hot
  · have neg := mul_neg_of_pos_of_neg positive (sub_neg.mpr cold)
    rw [adapt,min_eq_right (by linarith : x+η*(seen-goal) ≤ hi)]
    grind
  · subst seen
    simp [threshold_fixed η goal (show x ∈ Set.Icc lo hi from ⟨floor,cap⟩)]
  · have pos := mul_pos positive (sub_pos.mpr hot)
    unfold adapt
    have low : lo ≤ min hi (x + η*(seen-goal)) := le_min (by linarith) (by linarith)
    rw [max_eq_right low]
    grind

/-- After n silent windows, valid until the first nonzero observation.
No assumption is made about subsequent windows. -/
theorem silent_run (initial : θ 0 ∈ Set.Icc lo hi)
    (step : follows lo hi η goal θ activity) (rate : 0 ≤ η) (target : 0 ≤ goal)
    (n : ℕ) (quiet : ∀ i < n, activity i = 0) :
    θ n = max lo (θ 0 - (n:ℝ)*(η*goal)) := by
  have positive := mul_nonneg rate target
  induction n with
  | zero => simp [max_eq_right initial.1]
  | succ n ih =>
    have current := (bounded initial step n).2
    have cap : θ n + η*(0-goal) ≤ hi := by linarith
    rw [step,quiet n (by omega),adapt,min_eq_right cap,ih (fun i h => quiet i (by omega)),
        ← max_add_add_right]
    push_cast
    rw [← max_assoc,max_eq_left (by linarith : lo+η*(0-goal) ≤ lo)]
    ring_nf

/-- A saturated trajectory at the upper boundary can persist even at
a strictly positive target mismatch. -/
theorem saturated (order : lo ≤ hi) (rate : 0 < η) (above : goal < seen) :
    follows lo hi η goal (fun _ => hi) (fun _ => seen) :=
  fun _ => ((fixed_iff (show hi ∈ Set.Icc lo hi from ⟨order,le_rfl⟩) rate).mpr
    (Or.inr (Or.inr ⟨above,rfl⟩))).symm

/-- With no clipping the accumulated signed deviation is fixed entirely
by the two endpoint thresholds. -/
theorem balance (step : follows lo hi η goal θ activity) (n : ℕ)
    (free : ∀ i < n, θ i + η * (activity i-goal) ∈ Set.Icc lo hi) :
    η * ((∑ i ∈ Finset.range n, activity i) - n*goal) = θ n - θ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := free n (by omega)
    rw [step,adapt,min_eq_right h.2,max_eq_right h.1,Finset.sum_range_succ]
    push_cast
    linarith [ih (fun i h => free i (by omega))]

theorem imbalance_bound (initial : θ 0 ∈ Set.Icc lo hi)
    (step : follows lo hi η goal θ activity) (n : ℕ)
    (free : ∀ i < n, θ i + η * (activity i-goal) ∈ Set.Icc lo hi) :
    |η * ((∑ i ∈ Finset.range n, activity i) - n*goal)| ≤ hi-lo := by
  have endPoint := bounded initial step n
  rw [balance step n free,abs_le]
  constructor <;> linarith [initial.1,initial.2,endPoint.1,endPoint.2]

/-- A sampled exponential estimate with carry q. The increments already
include the age of each individual spike within its window. -/
theorem estimator_balance (a c : ℕ → ℝ) (q : ℝ)
    (step : ∀ i, a (i+1) = q*a i + c i) (n : ℕ) :
    (1-q) * (∑ i ∈ Finset.range n, a (i+1)) =
      q * (a 0 - a n) + ∑ i ∈ Finset.range n, c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, step n]
    ring

/-- If only rare inputs ever trigger spikes, their total rate increments
may be too small to sustain the target, regardless of the controller. -/
theorem rare_shortfall (a c : ℕ → ℝ) {q target : ℝ} (carry : q ∈ Set.Ico (0:ℝ) 1)
    (step : ∀ i, a (i+1) = q*a i + c i) (n : ℕ) (last : 0 ≤ a n)
    (limited : q*a 0 + ∑ i ∈ Finset.range n, c i < (1-q) * (n*target)) :
    ∑ i ∈ Finset.range n, a (i+1) < n*target := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr carry.2.le)
  rw [estimator_balance a c q step]
  linarith [mul_nonneg carry.1 last]

/-- At most seven total increments of size ten over twenty 25 ms windows
with a 100 ms decay and no initial activity imply a mean below 18 Hz.
This is a sufficient bound on the increments, not a count of stimuli. -/
theorem sparse_example (a c : ℕ → ℝ) (start : a 0 = 0) (last : 0 ≤ a 20)
    (step : ∀ i, a (i+1) = Real.exp (-(25/100))*a i + c i)
    (limited : ∑ i ∈ Finset.range 20, c i ≤ 70) :
    ∑ i ∈ Finset.range 20, a (i+1) < 20*18 := by
  have cap : Real.exp (-(25/100)) ≤ 4/5 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (25/100)]
  have carry : Real.exp (-(25/100)) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, by linarith⟩
  have bound : Real.exp (-(25/100))*a 0 + ∑ i ∈ Finset.range 20, c i <
      (1-Real.exp (-(25/100))) * ((20:ℕ)* (18:ℝ)) := by
    rw [start,mul_zero]
    norm_num
    linarith
  simpa using rare_shortfall a c carry step 20 last bound

end
end Research.Perception.RateControl
