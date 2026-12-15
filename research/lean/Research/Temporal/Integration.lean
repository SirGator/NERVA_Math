module

public import Mathlib

@[expose] public section

/-! LR-0075. Reduced subthreshold cell. Two nonnegative pulses, no reset,
no other drive. v(0)=0. Time and membrane decay constant have the same unit. -/
namespace Research.Temporal.Integration

noncomputable def potential (first second gap tau : ℝ) : ℝ :=
  first * Real.exp (-gap / tau) + second

theorem shorter_gap {a b t u τ : ℝ} (exc : 0 < a) (pos : 0 < τ) (earlier : t < u) :
    potential a b u τ < potential a b t τ := by
  unfold potential
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg earlier) pos)) exc) _

theorem slower_leak {a b gap t u : ℝ} (exc : 0 < a) (sep : 0 < gap)
    (pos : 0 < t) (lt : t < u) : potential a b gap t < potential a b gap u := by
  unfold potential
  have pos' := pos.trans lt
  have less : -gap/t < -gap/u := (div_lt_div_iff₀ pos pos').mpr (by nlinarith)
  exact add_lt_add_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr less) exc) _

theorem integration_radius {a b θ τ gap : ℝ} (first : 0 < a) (sub : b < θ)
    (pos : 0 < τ) : θ ≤ potential a b gap τ ↔ gap ≤ -τ * Real.log ((θ-b)/a) := by
  unfold potential
  rw [← sub_le_iff_le_add, ← div_le_iff₀' first, ← Real.log_le_log_iff (div_pos (sub_pos.mpr sub) first)
    (Real.exp_pos _), Real.log_exp, le_div_iff₀ pos]
  constructor <;> intro h <;> nlinarith

/-- Both orders have one event on each input. A common threshold can still
resolve the order if the second (less attenuated) drive differs. -/
theorem ordered_spikes {a b gap τ : ℝ} (ha : 0 < a) (h : a < b)
    (sep : 0 < gap) (pos : 0 < τ) :
    ∃ θ, b < θ ∧ θ ≤ potential a b gap τ ∧ potential b a gap τ < θ := by
  have loss : Real.exp (-gap / τ) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) pos)
  refine ⟨potential a b gap τ, ?_, le_rfl, ?_⟩
  · unfold potential
    exact lt_add_of_pos_left _ (mul_pos ha (Real.exp_pos _))
  · unfold potential
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr loss)]

/-- Bound driven by individual delivered charges, including any attenuation.
No assumed threshold floor after a previous burst or residual input. -/
theorem coincidence_floor {I : Type*} [Fintype I] (current : I → ℝ)
    {w θ residual : ℝ} (limited : ∀ i, current i ≤ w)
    (fire : θ ≤ residual + ∑ i, current i) :
    θ ≤ residual + Fintype.card I * w := by
  apply fire.trans
  apply add_le_add_right
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => limited i)

/-- At the coincidence target, an unselective third pulse can induce a
postsynaptic event while either test train alone still misses initially. -/
theorem background_assist {sum : ℝ} (initial : 0.91 ≤ sum) :
    1 ≤ potential sum 0.2 200 4000 := by
  unfold potential
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-200/4000))
    (show 0 ≤ sum by linarith)]

/-- Same two pulses. The order-sensitive wiring converts an exchange
of sources into a gap of one time constant instead of simultaneity. -/
theorem internal_selectivity {a b τ : ℝ} (pos : 0 < τ)
    (strong : 1 ≤ a+b) (left : a ≤ 0.6) (right : b ≤ 0.6) :
    1 ≤ potential a b 0 τ ∧ potential a b τ τ < 1 := by
  unfold potential
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one, neg_div, div_self pos.ne', Real.exp_neg]
  have low := Real.add_one_le_exp 1
  have inv : (Real.exp 1)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨strong,by nlinarith [mul_le_mul_of_nonneg_left inv (show 0 ≤ a by linarith)]⟩

end Research.Temporal.Integration
