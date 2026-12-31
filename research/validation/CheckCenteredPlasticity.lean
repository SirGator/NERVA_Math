import Research.Perception.SensoryAdaptation

/-!
Discrete local plasticity candidate. At time t, residuals use the two
old means. The magnitude update uses the new eligibility, indexed t+1.
All statements concern exact real arithmetic and supplied input streams.
-/
namespace Research.CenteredPlasticity
open Research.Perception.SensoryAdaptation
noncomputable section

abbrev Signal := ℕ → ℝ
abbrev UnitRange := Set.Icc (0 : ℝ) 1

/-- α for eligibility, β and γ for the presynaptic and local means. -/
def eligibility (α β γ mx mu e : ℝ) (x u : Signal) : Signal :=
  trace α (fun t => residual β x mx t * residual γ u mu t) e

theorem recurrence (α β γ mx mu e : ℝ) (x u : Signal) (t : ℕ) :
    eligibility α β γ mx mu e x u (t + 1) =
      (1 - α) * eligibility α β γ mx mu e x u t +
        α * ((x t - trace β x mx t) * (u t - trace γ u mu t)) := by
  unfold eligibility Perception.SensoryAdaptation.residual
  rw [trace, update]
  ring

private theorem mul_unit {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) :
    x * y ≤ 1 := (mul_le_of_le_one_left hy0 hx).trans hy

theorem eligibility_bound {α β γ mx mu e : ℝ} {x u : Signal}
    (a : α ∈ UnitRange) (b : β ∈ UnitRange) (c : γ ∈ UnitRange)
    (xm : mx ∈ UnitRange) (um : mu ∈ UnitRange) (init : |e| ≤ 1)
    (hx : ∀ t, x t ∈ UnitRange) (hu : ∀ t, u t ∈ UnitRange) (t : ℕ) :
    |eligibility α β γ mx mu e x u t| ≤ 1 := by
  refine abs_le.mpr (trace_interval a (abs_le.mp init) ?_ t)
  intro k
  apply abs_le.mp
  rw [abs_mul]
  exact mul_unit (abs_le.mpr (signed_residual_bounds b xm hx k))
    (abs_nonneg _) (abs_le.mpr (signed_residual_bounds c um hu k))

/-- The factor 1-α is essential even from a consistent initial state.
With a common rate, recover the EMA of the raw product from three traces. -/
theorem product_identity (α mx mu e : ℝ) (x u : Signal) (t : ℕ) :
    trace α (fun i => x i * u i) (mx * mu + (1 - α) * e) t =
      trace α x mx t * trace α u mu t +
        (1 - α) * eligibility α α α mx mu e x u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [recurrence, trace, ih]
    simp only [trace, update]
    ring

/-- A nonzero residual product can arise transiently even if both
signals are constant. No division at the endpoint α = 1. -/
theorem constant_trace (α mx mu e X U : ℝ) (n : ℕ) :
    eligibility α α α mx mu e (fun _ => X) (fun _ => U) (n + 1) =
      (1 - α)^(n + 1) * e +
        (1 - α)^n * (1 - (1 - α)^(n + 1)) * ((X - mx) * (U - mu)) := by
  induction n with
  | zero =>
    rw [recurrence]
    simp only [eligibility, trace, pow_zero]
    ring
  | succ n ih =>
    rw [recurrence, ih]
    have hx := constant_residual α mx X (n + 1)
    have hu := constant_residual α mu U (n + 1)
    unfold Perception.SensoryAdaptation.residual at hx hu
    rw [hx, hu]
    simp only [pow_succ]
    ring

/-- A matched constant presynaptic signal kills *new* evidence, even
with a variable postsynaptic stream. Old eligibility may persist. -/
theorem matched (α β γ X mu e : ℝ) (u : Signal) (n : ℕ) :
    eligibility α β γ X mu e (fun _ => X) u n = (1 - α)^n * e := by
  induction n with
  | zero => simp [eligibility, trace]
  | succ n ih =>
    rw [recurrence, ih, pow_succ]
    have h := initially_matched β X n
    unfold Perception.SensoryAdaptation.residual at h
    rw [h]
    ring

/-- Sign is a parameter of the connection. Only its magnitude changes. -/
def target (p W E : ℝ) : ℝ := if p * E > 0 then W else 0
def rate (η M E : ℝ) : ℝ := η * M * |E|
def write (p W η M E w : ℝ) : ℝ := update (rate η M E) w (target p W E)

theorem write_formula (p W η M E w : ℝ) :
    write p W η M E w = (1 - rate η M E) * w + rate η M E * target p W E := by
  unfold write update
  ring

theorem rate_bound {η M E : ℝ} (gate : η * M ∈ UnitRange) (e : |E| ≤ 1) :
    rate η M E ∈ UnitRange :=
  ⟨mul_nonneg gate.1 (abs_nonneg _), mul_unit gate.2 (abs_nonneg _) e⟩

theorem write_bound {W η M E w : ℝ} (p : ℝ) (hw : w ∈ Set.Icc 0 W)
    (q : rate η M E ∈ UnitRange) : write p W η M E w ∈ Set.Icc 0 W := by
  have cap := hw.1.trans hw.2
  apply update_interval q hw
  unfold target
  split <;> simp [cap]

theorem no_decay (p W η M E w : ℝ) (off : η = 0 ∨ M = 0 ∨ E = 0) :
    write p W η M E w = w := by
  rcases off with h | h | h <;> simp [write, update, rate, h]

/-- On the interior, opposite polarities always move in opposite
directions for nonzero evidence and a strictly positive rate. -/
theorem directions (p : ℝ) {W η M E w : ℝ} (hw : 0 < w) (cap : w < W)
    (q : 0 < rate η M E) (aligned : 0 < p * E) :
    w < write p W η M E w ∧ write (-p) W η M E w < w := by
  have opposite : ¬ 0 < -p * E := by rw [neg_mul]; linarith
  unfold write update target
  rw [ite_eq_left aligned, ite_eq_right opposite]
  exact ⟨lt_add_of_pos_right _ (mul_pos q (sub_pos.mpr cap)),
    add_lt_of_neg_right _ (mul_neg_of_pos_of_neg q (sub_neg.mpr hw))⟩

/-- For the same evidence, modulation and cap, complementary initial
magnitudes on opposite signs remain complementary. -/
theorem complementary (W η M E w : ℝ) :
    write 1 W η M E w + write (-1) W η M E (W - w) = W := by
  rcases lt_trichotomy E 0 with h | h | h
  · simp [write, update, target, h, h.not_gt]
    ring
  · simp [write, update, rate, h]
  · simp [write, update, target, h, h.not_gt]
    ring

def weights (p W η w : ℝ) (M E : Signal) : Signal
  | 0 => w
  | n + 1 => write p W η (M n) (E (n + 1)) (weights p W η w M E n)

theorem bounded_run {α β γ mx mu e W η w : ℝ} {x u M : Signal} (p : ℝ)
    (a : α ∈ UnitRange) (b : β ∈ UnitRange) (c : γ ∈ UnitRange)
    (xm : mx ∈ UnitRange) (um : mu ∈ UnitRange) (init : |e| ≤ 1)
    (hx : ∀ t, x t ∈ UnitRange) (hu : ∀ t, u t ∈ UnitRange)
    (hw : w ∈ Set.Icc 0 W) (gate : ∀ t, η * M t ∈ UnitRange) (n : ℕ) :
    weights p W η w M (eligibility α β γ mx mu e x u) n ∈ Set.Icc 0 W := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    exact write_bound p ih
      (rate_bound (gate n) (eligibility_bound a b c xm um init hx hu (n + 1)))

/-- Exact retention of an initial magnitude difference under a *shared*
stream. The network need not keep M or E fixed when a weight changes. -/
theorem retention (p W η w v : ℝ) (M E : Signal) (n : ℕ) :
    weights p W η w M E n - weights p W η v M E n =
      (w - v) * ∏ i ∈ Finset.range n, (1 - rate η (M i) (E (i + 1))) := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    rw [weights, weights, Finset.prod_range_succ, ← mul_assoc, ← ih]
    unfold write update
    ring

theorem frozen (p W η w : ℝ) (M E : Signal) (n : ℕ)
    (off : ∀ i < n, η = 0 ∨ M i = 0 ∨ E (i + 1) = 0) :
    weights p W η w M E n = w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weights, no_decay _ _ _ _ _ _ (off n (by omega))]
    exact ih fun i h => off i (by omega)

/-- Swapping both channels with their means and rates changes nothing
in the trace. Equal mean rates thus give an exact symmetry. -/
theorem exchange (α β γ mx mu e : ℝ) (x u : Signal) :
    eligibility α β γ mx mu e x u = eligibility α γ β mu mx e u x := by
  unfold eligibility
  congr 1
  funext t
  exact mul_comm _ _

def pulse (atBin : ℕ) (level : ℝ) : Signal := fun i => if i = atBin then level else 0

private theorem quiet {x : Signal} {n : ℕ} (a : ℝ) (zero : ∀ i < n, x i = 0) :
    trace a x 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace, ih (fun i h => zero i (by omega)), zero n (by omega)]
    simp [update]

private theorem pulse_mean (β X : ℝ) (k : ℕ) :
    trace β (pulse 0 X) 0 (k + 1) = β * X * (1 - β)^k := by
  induction k with
  | zero => simp [trace, pulse, update]
  | succ k ih =>
    rw [trace, ih, pow_succ]
    simp only [pulse, update, Nat.succ_ne_zero, ↓reduceIte]
    ring

theorem simultaneous (α β γ X U : ℝ) :
    eligibility α β γ 0 0 0 (pulse 0 X) (pulse 0 U) 1 = α * X * U := by
  rw [recurrence]
  simp [pulse, eligibility, trace]
  ring

/-- Measured immediately after the second single-bin input. k counts
empty bins strictly between inputs. There is no separate prefilter. -/
theorem delayed (α β γ X U : ℝ) (k : ℕ) :
    eligibility α β γ 0 0 0 (pulse 0 X) (pulse (k + 1) U) (k + 2) =
      -(α * β * (1 - β)^k * X * U) := by
  have empty (i : ℕ) (hi : i < k + 1) : pulse (k + 1) U i = 0 := by
    simp [pulse, hi.ne]
  have noEvidence : eligibility α β γ 0 0 0 (pulse 0 X) (pulse (k + 1) U) (k + 1) = 0 := by
    apply quiet
    intro i hi
    have old : trace γ (pulse (k + 1) U) 0 i = 0 :=
      quiet γ fun t ht => empty t (ht.trans hi)
    simp [Perception.SensoryAdaptation.residual, empty i hi, old]
  rw [recurrence, noEvidence, pulse_mean, quiet γ empty]
  simp [pulse]
  ring

theorem reversed (α β γ X U : ℝ) (k : ℕ) :
    eligibility α β γ 0 0 0 (pulse (k + 1) X) (pulse 0 U) (k + 2) =
      -(α * γ * (1 - γ)^k * X * U) := by
  rw [exchange, delayed]
  ring

/-- The first empty bin *after* the second pulse. Because both old
means can be positive, the new residual product can be positive too. -/
theorem delayed_tail (α β γ X U : ℝ) (k : ℕ) :
    eligibility α β γ 0 0 0 (pulse 0 X) (pulse (k + 1) U) (k + 3) =
      α * β * (1 - β)^k * X * U * ((1 - β) * γ - (1 - α)) := by
  have empty (i : ℕ) (hi : i < k + 1) : pulse (k + 1) U i = 0 := by
    simp [pulse, hi.ne]
  have mu : trace γ (pulse (k + 1) U) 0 (k + 2) = γ * U := by
    rw [trace, quiet γ empty]
    simp [update, pulse]
  rw [recurrence, delayed, pulse_mean, mu, pow_succ]
  simp [pulse]
  ring

theorem flip_iff {α β γ X U : ℝ} (k : ℕ) (a : 0 < α) (b : 0 < β) (slow : β < 1)
    (hx : 0 < X) (hu : 0 < U) :
    let E := eligibility α β γ 0 0 0 (pulse 0 X) (pulse (k + 1) U)
    E (k + 2) < 0 ∧ (0 < E (k + 3) ↔ 1 - α < (1 - β) * γ) := by
  have positive : 0 < α * β * (1 - β)^k * X * U :=
    mul_pos (mul_pos (mul_pos (mul_pos a b) (pow_pos (sub_pos.mpr slow) _)) hx) hu
  dsimp only
  rw [delayed, delayed_tail, mul_pos_iff_of_pos_left positive, sub_pos]
  exact ⟨neg_neg_of_pos positive, Iff.rfl⟩

/-- Concrete one-step readout at the last pulse. M = 1, W = 1, η = 1/2.
Only the timing changes. Reversing the lag has no effect at equal rates. -/
theorem timing_example :
    let E := eligibility (1 / 4) (1 / 2) (1 / 2) 0 0 0
    let read := fun e => (write 1 1 (1 / 2) 1 e (1 / 2), write (-1) 1 (1 / 2) 1 e (1 / 2))
    read (E (pulse 0 1) (pulse 0 1) 1) = (9 / 16, 7 / 16) ∧
    read (E (pulse 0 1) (pulse 1 1) 2) = (15 / 32, 17 / 32) ∧
    read (E (pulse 1 1) (pulse 0 1) 2) = (15 / 32, 17 / 32) ∧
    read (E (pulse 0 1) (pulse 2 1) 3) = (31 / 64, 33 / 64) := by
  dsimp only
  rw [simultaneous, delayed _ _ _ _ _ 0, reversed _ _ _ _ _ 0, delayed _ _ _ _ _ 1]
  norm_num [write, update, target, rate]

/-- Two copies see identical pulses. M opens for exactly one bin,
either the second pulse (early) or the first empty bin after it (late). -/
theorem gated_flip :
    let E := eligibility (7 / 8) (1 / 2) (1 / 2) 0 0 0 (pulse 0 1) (pulse 1 1)
    let final := fun p gate => weights p 1 (1 / 2) (1 / 2) (pulse gate 1) E 3
    E 2 = -7 / 16 ∧ E 3 = 7 / 128 ∧
      final 1 1 = 25 / 64 ∧ final (-1) 1 = 39 / 64 ∧
      final 1 2 = 263 / 512 ∧ final (-1) 2 = 249 / 512 := by
  dsimp only
  simp only [weights]
  rw [delayed _ _ _ _ _ 0, delayed_tail _ _ _ _ _ 0]
  norm_num [pulse, write, update, target, rate]

/-- Even a conditionally symmetric distribution of centered products can
move the mean weight. Decompose each step before taking any averages. -/
theorem drift_split {p : ℝ} (hp : p = 1 ∨ p = -1) (W η M E w : ℝ) :
    write p W η M E w - w =
      η * M * (W / 2) * (p * E) + rate η M E * (W / 2 - w) := by
  rcases hp with rfl | rfl <;> rcases lt_trichotomy E 0 with h | h | h
  all_goals simp [write, update, target, rate, h, h.not_gt]
  all_goals first | rw [abs_of_neg h] | rw [abs_of_pos h]
  all_goals ring

/-- Two possible updates from the same state, not two consecutive steps. -/
theorem mirrored_inputs {p : ℝ} (hp : p = 1 ∨ p = -1) (W η M E w : ℝ) :
    ((write p W η M E w - w) + (write p W η M (-E) w - w)) / 2 =
      rate η M E * (W / 2 - w) := by
  rw [drift_split hp, drift_split hp]
  simp only [rate, abs_neg]
  ring

/-- Equal room on both sides removes this one-step background bias.
At exactly zero and W the contact cannot recover by this rule alone. -/
def symmetricStep (W w signed : ℝ) : ℝ := w + signed * min w (W - w)

theorem symmetric_bounds {W w signed : ℝ} (hw : w ∈ Set.Icc 0 W)
    (hs : |signed| ≤ 1) : symmetricStep W w signed ∈ Set.Icc 0 W := by
  have hn := le_min hw.1 (sub_nonneg.mpr hw.2)
  have bound := mul_le_mul_of_nonneg_right hs hn
  rw [one_mul, ← abs_of_nonneg hn, ← abs_mul, abs_of_nonneg hn] at bound
  have h := abs_le.mp bound
  have low := min_le_left w (W - w)
  have high := min_le_right w (W - w)
  unfold symmetricStep
  constructor <;> linarith

theorem symmetric_mirror (W w signed : ℝ) :
    (symmetricStep W w signed + symmetricStep W w (-signed)) / 2 = w := by
  unfold symmetricStep
  ring

theorem symmetric_absorbing {W : ℝ} (h : 0 ≤ W) (signed : ℝ) :
    symmetricStep W 0 signed = 0 ∧ symmetricStep W W signed = W := by
  simp [symmetricStep, min_eq_left h, min_eq_right h]

end
end Research.CenteredPlasticity
