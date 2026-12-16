module

public import Research.Perception.RelayTransfer
public import Research.Conditioning.Balance

@[expose] public section

/-! LR-0089. A nonnegative excess threshold, immediately before an event.
Durations are real milliseconds. A spike adds α, then time elapses.
These lemmas do not assert that a given spike sequence is realized. -/

namespace Research.Perception.RelayAdaptation

open RelayTransfer
open Research.Conditioning.Balance

noncomputable section

def decay (dt : ℝ) : ℝ := Real.exp (-dt / 8)

def advance (α a dt : ℝ) (spike : Bool) : ℝ :=
  decay dt * (a + if spike then α else 0)

def fires (base excess excitation inhibition : ℝ) : Prop :=
  base + excess ≤ net excitation inhibition

variable {α a dt τ : ℝ}

theorem decay_positive (dt : ℝ) : 0 < decay dt := Real.exp_pos _

theorem decay_strict (positive : 0 < dt) : decay dt < 1 := by
  rw [decay, Real.exp_lt_one_iff]
  linarith

theorem shorter {u v : ℝ} (order : u < v) : decay v < decay u := by
  rw [decay, decay, Real.exp_lt_exp]
  linarith

theorem consecutive (u v : ℝ) : decay (u+v) = decay u * decay v := by
  unfold decay
  rw [← Real.exp_add]
  congr 1
  ring

theorem silent_split (α a u v : ℝ) :
    advance α (advance α a u false) v false = advance α a (u+v) false := by
  simp only [advance, consecutive, Bool.false_eq_true, ite_false, add_zero]
  ring

theorem nonnegative (rate : 0 ≤ α) (initial : 0 ≤ a) (dt : ℝ) (spike : Bool) :
    0 ≤ advance α a dt spike := by
  apply mul_nonneg (decay_positive _).le
  cases spike <;> simp [initial, add_nonneg initial rate]

theorem spike_gap (α a dt : ℝ) :
    advance α a dt true - advance α a dt false = decay dt * α := by
  simp [advance]
  ring

theorem fades (a α : ℝ) :
    Filter.Tendsto (fun dt => advance α a dt false) Filter.atTop (nhds 0) := by
  have neg := Filter.tendsto_neg_atTop_atBot.comp
    (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 8))
  have lim := (Real.tendsto_exp_atBot.comp neg).mul_const a
  simpa [advance,decay,Function.comp_def,neg_div] using lim

/-- Pre-event ceiling under a strictly positive minimum gap. -/
def ceiling (α τ : ℝ) : ℝ := decay τ * α / (1 - decay τ)

theorem ceiling_fixed (positive : 0 < τ) (α : ℝ) :
    advance α (ceiling α τ) τ true = ceiling α τ := by
  have nz := ne_of_gt (sub_pos.mpr (decay_strict positive))
  simp only [advance, ite_true, ceiling]
  field_simp
  ring

theorem step_bound (positive : 0 < τ) (rate : 0 ≤ α)
    (initial : 0 ≤ a) (bound : a ≤ ceiling α τ) (gap : τ ≤ dt) (spike : Bool) :
    advance α a dt spike ≤ ceiling α τ := by
  have d : decay dt ≤ decay τ := by
    rcases gap.eq_or_lt with h|h
    · exact le_of_eq (congrArg decay h.symm)
    · exact (shorter h).le
  calc
    _ ≤ decay dt * (a + α) := by
      apply mul_le_mul_of_nonneg_left _ (decay_positive _).le
      cases spike <;> simp [rate]
    _ ≤ decay τ * (ceiling α τ + α) :=
      mul_le_mul d (by linarith) (add_nonneg initial rate) (decay_positive _).le
    _ = _ := ceiling_fixed positive α

theorem separated_events (positive : 0 < τ) (rate : 0 ≤ α)
    (gap : ℕ → ℝ) (spike : ℕ → Bool) (state : ℕ → ℝ)
    (initial : state 0 = 0) (spacing : ∀ i, τ ≤ gap i)
    (step : ∀ i, state (i+1) = advance α (state i) (gap i) (spike i)) (n : ℕ) :
    state n ∈ Set.Icc (0:ℝ) (ceiling α τ) := by
  induction n with
  | zero =>
    rw [initial]
    exact ⟨le_rfl, div_nonneg (mul_nonneg (decay_positive _).le rate)
      (sub_nonneg.mpr (decay_strict positive).le)⟩
  | succ n ih =>
    rw [step]
    exact ⟨nonnegative rate ih.1 _ _, step_bound positive rate ih.1 ih.2 (spacing n) _⟩

theorem no_gap (α : ℝ) (n : ℕ) :
    Nat.iterate (fun x => advance α x 0 true) n 0 = (n:ℝ) * α := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [advance,decay, add_mul]

theorem transfer_iff (base excess e i : ℝ) :
    fires base excess e i ↔ base + excess + i ≤ e :=
  recruitment_iff e i (base+excess)

theorem weak_blocked (base e i : ℝ) (weak : e < base+i) (adapted : 0 ≤ a) :
    ¬ fires base a e i := by
  rw [transfer_iff]
  linarith

theorem suppression_band (base e i : ℝ) :
    fires base 0 e i ∧ ¬ fires base a e i ↔
      base + i ≤ e ∧ e < base + i + a := by
  rw [transfer_iff, transfer_iff, not_le, add_zero, add_right_comm base a i]

/-- At fixed membrane drive with positive surplus, passive relaxation
alone has an exact release time. Other sources of refractoriness are absent. -/
theorem release_time (positive : 0 < a) {margin : ℝ} (surplus : 0 < margin)
    (base α dt : ℝ) :
    fires base (advance α a dt false) (base+margin) 0 ↔
      8 * Real.log (a/margin) ≤ dt := by
  rw [transfer_iff]
  simp only [advance, decay, Bool.false_eq_true, ite_false, add_zero, add_le_add_iff_left]
  rw [← le_div_iff₀ positive, ← Real.log_le_log_iff (Real.exp_pos _) (div_pos surplus positive),
    Real.log_exp, Real.log_div surplus.ne' positive.ne', Real.log_div positive.ne' surplus.ne']
  constructor <;> intro h <;> linarith

theorem weaker_preferred (weak strong x y r : ℝ) (noise : 0 ≤ r) :
    (∃ limit, exclusive (weak-x) (strong-y) limit r) ↔ strong-weak + 2*r < y-x := by
  rw [single_margin noise]
  constructor <;> intro h <;> linarith

/-- Same number of spikes does not fix the threshold at a later probe. -/
theorem early_late (positive : 0 < α) (wait : 0 < dt) :
    advance α (advance α 0 dt true) dt false <
      advance α (advance α 0 dt false) dt true := by
  simp only [advance, Bool.false_eq_true, ite_false, ite_true, zero_add, add_zero, mul_zero]
  exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left positive (decay_strict wait))
    (decay_positive dt)

end
end Research.Perception.RelayAdaptation
