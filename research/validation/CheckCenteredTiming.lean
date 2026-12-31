import Research.Perception.SensoryAdaptation

/-!
A single isolated pair, zero old means and eligibility. Index t = 0 is
the first occupied bin. The input filter includes the current arrival.
Only one pulse enters that filter, so clipping is inactive for a unit
pulse and a decay in [0,1]. All statements are about real arithmetic.
-/
namespace Research.CenteredTiming
open Research.Perception.SensoryAdaptation
noncomputable section

abbrev Signal := ℕ → ℝ

def pulse (d : ℕ) (X : ℝ) : Signal := fun i => if i = d then X else 0

def causal (ρ : ℝ) (x : Signal) : Signal
  | 0 => x 0
  | t + 1 => ρ * causal ρ x t + x (t + 1)

/-- Both residuals use the old mean. Index t+1 includes sample t. -/
def evidence (α β γ : ℝ) (x u : Signal) : Signal :=
  trace α (fun i => residual β x 0 i * residual γ u 0 i) 0

theorem exchange (α β γ : ℝ) (x u : Signal) :
    evidence α β γ x u = evidence α γ β u x := by
  unfold evidence
  congr 1
  funext t
  exact mul_comm _ _

private theorem quiet {x : Signal} {t : ℕ} (a : ℝ) (h : ∀ i < t, x i = 0) :
    trace a x 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace, ih (fun i hi => h i (by omega)), h t (by omega)]
    simp [update]

private theorem first (α β γ : ℝ) (x u : Signal) (t : ℕ)
    (h : ∀ i < t, u i = 0) :
    evidence α β γ x u (t + 1) = α * residual β x 0 t * u t := by
  have initial : evidence α β γ x u t = 0 := by
    apply quiet
    intro i hi
    have hu := quiet (x := u) (t := i) γ (fun j hj => h j (hj.trans hi))
    simp [Perception.SensoryAdaptation.residual, hu, h i hi]
  unfold evidence at initial ⊢
  rw [trace, initial]
  simp only [update, Perception.SensoryAdaptation.residual, quiet γ h]
  ring

theorem early_filter (ρ X : ℝ) (t : ℕ) :
    causal ρ (pulse 0 X) t = ρ ^ t * X := by
  induction t with
  | zero => simp [causal, pulse]
  | succ t ih =>
    rw [causal, ih, pow_succ]
    simp only [pulse, Nat.succ_ne_zero, ↓reduceIte]
    ring

private theorem late_filter (ρ X : ℝ) {i t : ℕ} (h : i ≤ t) :
    causal ρ (pulse t X) i = pulse t X i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [causal, ih (by omega)]
    simp [pulse, show i ≠ t by omega]

/-- With k empty bins, this is the centered presynaptic value at the
second pulse, divided by the amplitude of the first pulse. -/
def lag (β ρ : ℝ) : Signal
  | 0 => ρ - β
  | k + 1 => (1 - β) * lag β ρ k - (1 - ρ) * ρ ^ (k + 1)

theorem filtered_residual (β ρ X : ℝ) (k : ℕ) :
    residual β (causal ρ (pulse 0 X)) 0 (k + 1) = lag β ρ k * X := by
  induction k with
  | zero =>
    simp only [Perception.SensoryAdaptation.residual, trace, update, early_filter, lag, pow_zero]
    ring
  | succ k ih =>
    unfold Perception.SensoryAdaptation.residual at ih ⊢
    rw [trace, update, lag, early_filter, early_filter, pow_succ ρ (k + 1)]
    rw [early_filter] at ih
    linear_combination (1 - β) * ih

/-- No singularity when ρ = 1 - β: use lag itself at this point. -/
theorem lag_identity (β ρ : ℝ) (k : ℕ) :
    (1 - β - ρ) * lag β ρ k = (1 - ρ) * ρ ^ (k + 1) - β * (1 - β) ^ (k + 1) := by
  induction k with
  | zero => simp only [lag]; ring
  | succ k ih =>
    rw [lag, pow_succ ρ (k + 1), pow_succ (1 - β) (k + 1)]
    linear_combination (1 - β) * ih

/-- Exact solution at the equal-decay point of lag_identity. -/
theorem equal_decay (β : ℝ) (k : ℕ) :
    lag β (1 - β) k = (1 - β) ^ k * (1 - (k + 2 : ℝ) * β) := by
  induction k with
  | zero => simp [lag]; ring
  | succ k ih =>
    rw [lag, ih, pow_succ]
    push_cast
    ring

/-- The two evidence values immediately after the second pulse. -/
def forward (α β γ ρ X U : ℝ) (k : ℕ) : ℝ :=
  evidence α β γ (causal ρ (pulse 0 X)) (pulse (k + 1) U) (k + 2)

def backward (α β γ ρ X U : ℝ) (k : ℕ) : ℝ :=
  evidence α β γ (causal ρ (pulse (k + 1) X)) (pulse 0 U) (k + 2)

theorem forward_eq (α β γ ρ X U : ℝ) (k : ℕ) :
    forward α β γ ρ X U k = α * X * U * lag β ρ k := by
  unfold forward
  rw [first, filtered_residual]
  · simp [pulse]
    ring
  · intro i hi
    simp [pulse, hi.ne]

theorem backward_eq (α β γ ρ X U : ℝ) (k : ℕ) :
    backward α β γ ρ X U k = -(α * X * U * γ * (1 - γ) ^ k) := by
  have mean : trace γ (pulse 0 U) 0 (k + 1) = γ * U * (1 - γ) ^ k := by
    induction k with
    | zero => simp [trace, update, pulse]
    | succ k ih =>
      rw [trace, ih, pow_succ]
      simp only [pulse, update, Nat.succ_ne_zero, ↓reduceIte]
      ring
  unfold backward
  rw [exchange, first]
  · rw [Perception.SensoryAdaptation.residual, mean, late_filter ρ X le_rfl]
    simp [pulse]
    ring
  · intro i hi
    rw [late_filter ρ X hi.le]
    simp [pulse, hi.ne]

/-- Without a tail, equal averaging rates erase the distinction between orders. -/
theorem no_tail (α β X U : ℝ) (k : ℕ) :
    forward α β β 0 X U k = backward α β β 0 X U k := by
  have h : lag β 0 k = -β * (1 - β) ^ k := by
    induction k with
    | zero => simp [lag]
    | succ k ih =>
      rw [lag, ih, pow_succ (1 - β)]
      simp only [zero_pow (Nat.succ_ne_zero k)]
      ring
  rw [forward_eq, backward_eq, h]
  ring

theorem separation_iff {α γ X U : ℝ} (β ρ : ℝ) (k : ℕ)
    (a : 0 < α) (g : 0 < γ) (slow : γ < 1) (hx : 0 < X) (hu : 0 < U) :
    backward α β γ ρ X U k < 0 ∧
      (0 < forward α β γ ρ X U k ↔ 0 < lag β ρ k) := by
  have p := mul_pos (mul_pos a hx) hu
  rw [backward_eq, forward_eq, mul_pos_iff_of_pos_left p]
  exact ⟨neg_neg_of_pos (mul_pos (mul_pos p g) (pow_pos (sub_pos.mpr slow) _)), Iff.rfl⟩

/-- With passive decay the response can cross from positive to
nonpositive only once. This includes the equal-decay case. -/
theorem no_recovery {β ρ : ℝ} (hb : β ≤ 1) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    {k n : ℕ} (h : lag β ρ k ≤ 0) (kn : k ≤ n) : lag β ρ n ≤ 0 := by
  induction n, kn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [lag]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) ih).trans
      (mul_nonneg (sub_nonneg.mpr hr') (pow_nonneg hr _)))

/-- Envelopes for the 5 ms clock with a 10 ms input trace and a 200 ms
mean. No floating-point approximation is used in this conditional proof. -/
theorem cutoff {β ρ : ℝ} (hb : β ∈ Set.Icc (0.024 : ℝ) 0.025)
    (hr : ρ ∈ Set.Icc (0.606 : ℝ) 0.607) (k : ℕ) :
    (k < 5 → 0 < lag β ρ k) ∧ (5 ≤ k → lag β ρ k < 0) := by
  obtain ⟨hb0,hb1⟩ := hb
  obtain ⟨hr0,hr1⟩ := hr
  have b : β < 1 := by linarith
  have p : 0 < ρ := by linarith
  have r : ρ < 1 := by linarith
  have q : 0 < 1 - β - ρ := by linarith
  have pos : 0 < lag β ρ 4 := by
    rw [← mul_pos_iff_of_pos_left q, lag_identity, sub_pos]
    calc
      β * (1 - β) ^ (4 + 1) ≤ 0.025 * (0.976 : ℝ) ^ 5 := by
        gcongr; linarith
      _ < 0.393 * (0.606 : ℝ) ^ 5 := by norm_num
      _ ≤ (1 - ρ) * ρ ^ (4 + 1) := by gcongr; linarith
  have neg : lag β ρ 5 < 0 := by
    rw [← mul_lt_mul_iff_right₀ q, mul_zero, lag_identity, sub_neg]
    calc
      (1 - ρ) * ρ ^ (5 + 1) ≤ 0.394 * (0.607 : ℝ) ^ 6 := by
        gcongr; linarith
      _ < 0.024 * (0.975 : ℝ) ^ 6 := by norm_num
      _ ≤ β * (1 - β) ^ (5 + 1) := by gcongr; linarith
  constructor
  · intro h
    exact lt_of_not_ge (fun hn => pos.not_ge (no_recovery b.le p.le r.le hn (by omega)))
  · intro h
    induction k, h using Nat.le_induction with
    | base => exact neg
    | succ k _ ih =>
      rw [lag]
      exact sub_neg.mpr ((mul_neg_of_pos_of_neg (sub_pos.mpr b) ih).trans
        (mul_pos (sub_pos.mpr r) (pow_pos p _)))

/-- Rigorous enclosures of the exponential factors used in the example. -/
theorem clock_bounds :
    1 - Real.exp (-5 / 200) ∈ Set.Icc (0.024 : ℝ) 0.025 ∧
    Real.exp (-5 / 10) ∈ Set.Icc (0.606 : ℝ) 0.607 := by
  constructor
  · have h := abs_le.mp (Real.exp_bound (x := -5 / 200) (n := 3) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith
  · have h := abs_le.mp (Real.exp_bound (x := -5 / 10) (n := 6) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith

/-- At the example's time constants, the second pulse gives strictly
opposite signs up to 25 ms and two negative signs from 30 ms onwards. -/
theorem five_ms {X U : ℝ} (hx : 0 < X) (hu : 0 < U) (k : ℕ) :
    let α := 1 - Real.exp (-5 / 20)
    let β := 1 - Real.exp (-5 / 200)
    let ρ := Real.exp (-5 / 10)
    backward α β β ρ X U k < 0 ∧
      (k < 5 → 0 < forward α β β ρ X U k) ∧
      (5 ≤ k → forward α β β ρ X U k < 0) := by
  dsimp only
  have a : 0 < 1 - Real.exp (-5 / 20) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨hb,hr⟩ := clock_bounds
  have ⟨neg, sep⟩ := separation_iff (1 - Real.exp (-5 / 200)) (Real.exp (-5 / 10)) k a
    (by linarith [hb.1] : 0 < 1 - Real.exp (-5 / 200)) (by linarith [hb.2]) hx hu
  exact ⟨neg, fun h => sep.mpr ((cutoff hb hr k).1 h), fun h => by
    rw [forward_eq]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos a hx) hu) ((cutoff hb hr k).2 h)⟩

/-- While all contributions are additive and passive, correcting for the
whole local history recovers the other input's voltage at every step. -/
theorem subtract_history (δ : ℝ) (own other : Signal) (t : ℕ) :
    causal δ (fun i => own i + other i) t - causal δ own t = causal δ other t := by
  induction t with
  | zero => simp [causal]
  | succ t ih =>
    rw [causal, causal, causal]
    linear_combination δ * ih

/-- One passive step, including the rule c' = min(c*, V) after a possible
reset to zero. All components before the reset are nonnegative. -/
theorem passive_reset_step {δ c y a b : ℝ} (hd : 0 ≤ δ) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (reset : Bool) :
    let V := δ * (c + y) + (a + b)
    let C := δ * c + a
    V - C = δ * y + b ∧ min C (if reset then 0 else V) = if reset then 0 else C := by
  dsimp only
  constructor
  · ring
  · have own : 0 ≤ δ * c + a := by positivity
    have other : 0 ≤ δ * y + b := by positivity
    cases reset
    · exact min_eq_left (show δ * c + a ≤ δ * (c + y) + (a + b) by linarith)
    · exact min_eq_right own

/-- At fixed input x, centering the corrected voltage gives the same
trace as centering the voltage made by the other input alone. -/
theorem corrected_evidence (α β γ δ : ℝ) (own other x : Signal) :
    evidence α β γ x (fun t => causal δ (fun i => own i + other i) t - causal δ own t) =
      evidence α β γ x (causal δ other) := by
  exact congrArg (evidence α β γ x) (funext (subtract_history δ own other))

/-- If the other input vanishes, full subtraction eliminates all evidence
from rest. No condition on the filtered presynaptic signal is needed. -/
theorem isolated_corrected (α β γ δ : ℝ) (own x : Signal) (t : ℕ) :
    evidence α β γ x (fun i => causal δ (fun j => own j + 0) i - causal δ own i) t = 0 := by
  rw [corrected_evidence]
  have zero : causal δ (fun _ => 0) = fun _ => 0 := by
    funext i
    induction i with
    | zero => rfl
    | succ i ih => simp [causal, ih]
  rw [zero]
  apply quiet
  intro i _
  have h : trace γ (fun _ => 0) 0 i = 0 := quiet γ (fun _ _ => rfl)
  simp [Perception.SensoryAdaptation.residual, h]

/-- Subtracting only the newest arrival leaves a spurious tail even
when this synapse is the sole input. -/
theorem subtract_current (δ X : ℝ) (k : ℕ) :
    causal δ (pulse 0 X) (k + 1) - pulse 0 X (k + 1) = δ ^ (k + 1) * X := by
  rw [early_filter]
  simp [pulse]

/-- An isolated arrival can already produce positive evidence one bin later
when correction ignores the decaying residue and the prefilter outlasts β.
X is the amplitude used for the presynaptic trace, A the voltage increment. -/
theorem immediate_self_bias (α β γ ρ δ X A : ℝ) :
    evidence α β γ (causal ρ (pulse 0 X))
      (fun i => causal δ (pulse 0 A) i - pulse 0 A i) 2 = α * X * δ * A * (ρ - β) := by
  have silent : ∀ i < 1, causal δ (pulse 0 A) i - pulse 0 A i = 0 := by
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0, causal, sub_self]
  rw [first _ _ _ _ _ 1 silent, filtered_residual β ρ X 0, subtract_current δ A 0]
  simp [lag]
  ring

end
end Research.CenteredTiming
