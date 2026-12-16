module

public import Research.Perception.RateStability
public import Research.Perception.RelayAdaptation
public import Research.Perception.RelayTransfer

@[expose] public section

/-! LR-0090-B. Exact-real comparison for the slow threshold at 25 ms
maintenance times. The measured rate (Hz) and unsigned local arrival
strength (per second) are inputs from the completed observation.
The fast spike-dependent excess is kept separate. -/
namespace Research.Perception.RateAccess

open Scaling.Activity RelayAdaptation

noncomputable section

def request (η a : ℝ) := max (-0.035) (min 0.035 (η*(a-18)))

def permitted (η a supply : ℝ) :=
  if 4 ≤ supply then request η a else max 0 (request η a)

def maintain (η a supply θ : ℝ) :=
  adapt 0.55 1.50 1 0 (permitted η a supply) θ

variable {η a supply θ : ℝ}

theorem threshold_range (η a supply θ : ℝ) :
    maintain η a supply θ ∈ Set.Icc (0.55:ℝ) 1.50 :=
  threshold_interval _ _ _ _ _ _ (by norm_num)

theorem requested_step (η a supply : ℝ) : |permitted η a supply| ≤ 0.035 := by
  have limits : request η a ∈ Set.Icc (-0.035:ℝ) 0.035 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  rw [abs_le,permitted]
  split
  · exact limits
  · exact ⟨(by norm_num : (-0.035:ℝ) ≤ 0).trans (le_max_left _ _),
      max_le (by norm_num) limits.2⟩

theorem bounded_change (legal : θ ∈ Set.Icc (0.55:ℝ) 1.50) (η a supply : ℝ) :
    |maintain η a supply θ - θ| ≤ 0.035 := by
  have h := RateControl.step_bound (goal:=0) (seen:=permitted η a supply)
    legal (by norm_num : (0:ℝ) ≤ 1)
  simp only [sub_zero,one_mul] at h
  exact h.trans (requested_step ..)

theorem drop_iff (positive : 0 < η) (legal : θ ∈ Set.Icc (0.55:ℝ) 1.50) :
    maintain η a supply θ < θ ↔ 0.55 < θ ∧ a < 18 ∧ 4 ≤ supply := by
  have down : request η a < 0 ↔ a < 18 := by
    norm_num [request,max_lt_iff,min_lt_iff]
    rw [← mul_zero η,mul_lt_mul_iff_right₀ positive,sub_neg]
  have gate : permitted η a supply < 0 ↔ a < 18 ∧ 4 ≤ supply := by
    by_cases ok : 4 ≤ supply <;> simp [permitted,ok,max_lt_iff,down]
  simp [maintain,adapt,max_lt_iff,min_lt_iff,not_lt_of_ge legal.2,gate]

theorem rise_iff (positive : 0 < η) (legal : θ ∈ Set.Icc (0.55:ℝ) 1.50) :
    θ < maintain η a supply θ ↔ θ < 1.50 ∧ 18 < a := by
  have up : 0 < request η a ↔ 18 < a := by
    norm_num [request,lt_max_iff,lt_min_iff,mul_pos_iff_of_pos_left positive]
  have gate : 0 < permitted η a supply ↔ 18 < a := by
    by_cases ok : 4 ≤ supply <;> simp [permitted,ok,lt_max_iff,up]
  simp [maintain,adapt,lt_max_iff,lt_min_iff,not_lt_of_ge legal.1,gate]

/-- When neither the inner clip nor the negative-update gate changes the
increment, the stability results for the proportional controller apply. -/
theorem proportional (rate : 0 ≤ η) (small : |η*(a-18)| ≤ 0.035)
    (openGate : 4 ≤ supply ∨ 18 ≤ a) :
    maintain η a supply θ = adapt 0.55 1.50 η 18 a θ := by
  have req : request η a = η*(a-18) := by
    rw [request,min_eq_right (abs_le.mp small).2,max_eq_right (abs_le.mp small).1]
  have exactStep : permitted η a supply = η*(a-18) := by
    rw [permitted,req]
    split
    · rfl
    · exact max_eq_right (mul_nonneg rate (sub_nonneg.mpr (openGate.resolve_left (by assumption))))
  simp [maintain,adapt,exactStep]

/-- Sufficient conditions for the two limits in this more restrictive
controller. Neither the response assumption nor admission at every
window follows from clipping. -/
theorem conditional_limits {m M ref : ℝ} (feedback : RateStability.Band η m M)
    (valid : ref ∈ Set.Icc (0.55:ℝ) 1.50) (x observed strength : ℕ → ℝ)
    (step : ∀ i, x (i+1) = maintain η (observed i) (strength i) (x i))
    (small : ∀ i, |η * (observed i-18)| ≤ 0.035)
    (allowed : ∀ i, 4 ≤ strength i ∨ 18 ≤ observed i)
    (control : ∀ i, RateStability.response m M 18 ref 0 (x i) (observed i)) :
    Filter.Tendsto x Filter.atTop (nhds ref) ∧ Filter.Tendsto observed Filter.atTop (nhds 18) := by
  have aligned : RateControl.follows 0.55 1.50 η 18 x observed := by
    intro i
    rw [step,proportional feedback.positive.le (small i) (allowed i)]
  exact ⟨RateStability.threshold_limit feedback valid aligned control,
    RateStability.activity_limit feedback valid aligned control⟩

/-- Two decaying estimates without any new input between measurements.
A sufficiently long pause can close the supply gate even as rate falls. -/
theorem rest_gate (positive : 0 < η) (legal : θ ∈ Set.Icc (0.55:ℝ) 1.50)
    (rate strength dt τ : ℝ) :
    maintain η (rate * Real.exp (-(dt/100))) (strength * Real.exp (-(dt/τ))) θ < θ ↔
      0.55 < θ ∧ rate < 18 * Real.exp (dt/100) ∧ 4 * Real.exp (dt/τ) ≤ strength := by
  have ps : 0 < Real.exp (dt/τ) := Real.exp_pos _
  rw [drop_iff positive legal, Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_lt_iff₀ (Real.exp_pos _), le_div_iff₀ ps]

theorem quiet_step (rate : 0 ≤ η) (legal : θ ∈ Set.Icc (0.55:ℝ) 1.50) :
    maintain η 0 supply θ =
      max 0.55 (θ - (if 4 ≤ supply then min 0.035 (η*18) else 0)) := by
  have req : request η 0 = -min 0.035 (η*18) := by
    unfold request
    rw [min_eq_right (by linarith : η*(0-18) ≤ 0.035),max_def,min_def]
    split_ifs <;> linarith
  have nn := le_min (by norm_num : (0:ℝ) ≤ 0.035) (mul_nonneg rate (by norm_num : (0:ℝ) ≤ 18))
  by_cases ok : 4 ≤ supply
  · simp only [maintain,adapt,permitted,ok,ite_true,req,sub_zero,one_mul,← sub_eq_add_neg]
    rw [min_eq_right ((sub_le_self _ nn).trans legal.2)]
  · simp [maintain,adapt,permitted,ok,req,max_eq_left (neg_nonpos.mpr nn),min_eq_right legal.2]

def eligible (s : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, if 4 ≤ s i then (1:ℝ) else 0

/-- Zero measured rate is stronger than absence of a spike in the last
window, since a running rate estimate may still be positive. -/
theorem quiet_run (rate : 0 ≤ η) (s x : ℕ → ℝ)
    (initial : x 0 ∈ Set.Icc (0.55:ℝ) 1.50)
    (n : ℕ) (step : ∀ i < n, x (i+1) = maintain η 0 (s i) (x i)) :
    x n = max 0.55 (x 0 - eligible s n * min 0.035 (η*18)) := by
  have nn := le_min (by norm_num : (0:ℝ) ≤ 0.035) (mul_nonneg rate (by norm_num : (0:ℝ) ≤ 18))
  induction n with
  | zero => simp [eligible,max_eq_right initial.1]
  | succ n ih =>
    have inside : x n ∈ Set.Icc (0.55:ℝ) 1.50 := by
      cases n with
      | zero => exact initial
      | succ k =>
        rw [step k (by omega)]
        exact threshold_range ..
    rw [step n (by omega),quiet_step rate inside,ih (fun i h => step i (by omega)),
        eligible,eligible,Finset.sum_range_succ,← max_sub_sub_right,← max_assoc]
    have nn' : 0 ≤ if 4 ≤ s n then min 0.035 (η*18) else 0 := by split <;> linarith
    rw [max_eq_left (sub_le_self _ nn')]
    split <;> ring_nf

/-- First probe after a run of zero estimated rates. The drive has
a contemporaneous inhibitory subtraction and a fast offset. -/
theorem reopens_iff (rate : 0 ≤ η) (s x : ℕ → ℝ)
    (initial : x 0 ∈ Set.Icc (0.55:ℝ) 1.50)
    (n : ℕ) (step : ∀ i < n, x (i+1) = maintain η 0 (s i) (x i))
    (fast drive inhibition : ℝ) :
    fires (x n) fast drive inhibition ↔
      0.55 + fast + inhibition ≤ drive ∧
      x 0 + fast + inhibition - drive ≤ eligible s n * min 0.035 (η*18) := by
  rw [transfer_iff,quiet_run rate s x initial n step,
    ← max_add_add_right,← max_add_add_right,max_le_iff]
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

/-- Input magnitude may allow lowering even when the only incoming
signal is inhibitory. Sign enters the firing test separately. -/
theorem unsigned_input :
    maintain (1/500) 0 (4+0) 1 = maintain (1/500) 0 (0+4) 1 ∧
    maintain (1/500) 0 (0+4) 1 < 1 ∧
    fires (maintain (1/500) 0 (4+0) 1) 0 4 0 ∧
    ¬ fires (maintain (1/500) 0 (0+4) 1) 0 0 4 := by
  norm_num [transfer_iff,maintain,permitted,request,adapt,max_def,min_def]

theorem no_rest_spike (η a supply θ : ℝ) {fast inhibition : ℝ} (f : 0 ≤ fast)
    (i : 0 ≤ inhibition) : ¬ fires (maintain η a supply θ) fast 0 inhibition := by
  rw [transfer_iff]
  linarith [(threshold_range η a supply θ).1]

/-- For an evaluated non-strict comparator the exact boundary is zero.
An event-driven simulator need not evaluate it in an empty interval. -/
theorem zero_boundary (θ : ℝ) : fires θ 0 0 0 ↔ θ ≤ 0 := by
  simp [transfer_iff]

theorem induced_rest_response :
    let low := adapt 0 1 (1/100) 18 0 (1/10)
    low = 0 ∧ fires low 0 0 0 := by
  norm_num [adapt,zero_boundary,max_def,min_def]

/-- The order of two thresholds matters at fixed drives even if their
multiset, the mean and the activity budget constraints are unchanged. -/
theorem reassignment :
    fires 0.6 0 0.8 0 ∧ ¬ fires 1.3 0 0.4 0 ∧
    ¬ fires 1.3 0 0.8 0 ∧ ¬ fires 0.6 0 0.4 0 := by
  norm_num [transfer_iff]

/-- With separate learned thresholds, the admissible lateral loads
must preserve both the weak response and the rejection of a rival. -/
theorem selective_iff (own rival x y inhibOwn inhibRival fastOwn fastRival r : ℝ)
    (noise : 0 ≤ r) :
    RelayTransfer.exclusive (own-inhibOwn-x-fastOwn)
      (rival-inhibRival-y-fastRival) 0 r ↔
      x + fastOwn + inhibOwn + r ≤ own ∧ rival + r < y + fastRival + inhibRival := by
  rw [RelayTransfer.robust_cut noise]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

end
end Research.Perception.RateAccess
