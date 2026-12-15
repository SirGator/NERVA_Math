module

public import Mathlib

@[expose] public section

/-! Scalar envelope of a receiving cell. The first, recovered pulse
has twice the gain of an immediate successor. No claim about the full
spiking network follows without a domination argument. -/
namespace Research.Generalization.SignalStability

def gain (quiet : ℕ) (age : Option ℕ) : ℝ :=
  match age with
  | none => 2
  | some elapsed => if quiet ≤ elapsed then 2 else 1

theorem recovered_iff (quiet age : ℕ) :
    gain quiet (some age) = 2 ↔ quiet ≤ age := by
  simp [gain]

theorem selective_window {x threshold : ℝ} {age quiet : ℕ} (recent : age < quiet) :
    (threshold ≤ gain quiet none * x ∧ gain quiet (some age) * x < threshold) ↔
    threshold / 2 ≤ x ∧ x < threshold := by
  simp [gain, not_le.mpr recent]
  intro _
  constructor <;> intro h <;> linarith

/-- Joint feasibility under a constant multiplier. High enough gain
must relay the cue, but feedback must stay below unity. -/
theorem constant_feasible_iff {cue feedback threshold : ℝ}
    (hc : 0 < cue) (hf : 0 < feedback) (ht : 0 ≤ threshold) :
    (∃ g : ℝ, 0 ≤ g ∧ threshold ≤ g * cue ∧ g * feedback < 1) ↔
      threshold * feedback < cue := by
  constructor
  · rintro ⟨g, _, h, k⟩
    nlinarith [mul_le_mul_of_nonneg_right h hf.le, mul_lt_mul_of_pos_right k hc]
  · intro h
    refine ⟨threshold / cue, div_nonneg ht hc.le, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hc.ne']
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hc, one_mul]
      exact h

theorem degree_growth_limit {weight : ℝ} (pos : 0 < weight) :
    ∃ d : ℕ, 1 < d * weight := by
  obtain ⟨d, h⟩ := exists_nat_gt (1 / weight)
  exact ⟨d, (div_lt_iff₀ pos).mp h⟩

theorem delayed_return_defeats_recovery (q : ℕ) :
    gain q (some q) * (0.6 : ℝ) > 1 ∧ (0.6 : ℝ) < 1 := by norm_num [gain]

end Research.Generalization.SignalStability
