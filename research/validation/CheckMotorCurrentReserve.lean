import Research.ActionChoice.MotorInput
import NERVA.Dynamics.Membrane

namespace Research.ActionChoice.MotorInput

noncomputable section

/-- Current-to-voltage coefficient of a passive constant-current LIF prefix,
    in seconds for the current convention used by the membrane model. -/
def lifCurrentResponse (p : NERVA.LifParams) (dtUs : ℕ) : ℝ :=
  (p.tauMUs / 1_000_000) * (1 - NERVA.decayFactor dtUs p.tauMUs)

theorem lifCurrentResponse_nonneg (p : NERVA.LifParams) (dtUs : ℕ) :
    0 ≤ lifCurrentResponse p dtUs := by
  exact mul_nonneg (div_nonneg p.tauM_pos.le (by norm_num))
    (sub_nonneg.mpr (NERVA.decayFactor_le_one dtUs p.tauM_pos))

theorem lifAdvance_current_change (p : NERVA.LifParams) (dtUs : ℕ)
    (potential current next : ℝ) :
    NERVA.lifAdvance p next potential dtUs =
      NERVA.lifAdvance p current potential dtUs + lifCurrentResponse p dtUs * (next - current) := by
  unfold NERVA.lifAdvance NERVA.decayTowards NERVA.lifEquilibrium lifCurrentResponse
  ring

/-- At one eligible decision batch after a passive LIF prefix, account for
    fixed retained inputs separately from the constant-current contribution. -/
theorem lif_current_reserve_iff (p : NERVA.LifParams) (dtUs : ℕ)
    {potential current cap retainedInput threshold loss : ℝ} (ordered : current ≤ cap) :
    (∃ next ∈ Set.Icc current cap,
      threshold ≤ NERVA.lifAdvance p next potential dtUs + retainedInput - loss) ↔
      loss ≤ NERVA.lifAdvance p current potential dtUs + retainedInput - threshold +
        lifCurrentResponse p dtUs * (cap - current) := by
  rw [← current_reserve_iff ordered (lifCurrentResponse_nonneg p dtUs)]
  constructor
  · rintro ⟨next, bounds, fires⟩
    rw [lifAdvance_current_change p dtUs potential current next] at fires
    exact ⟨next, bounds, by linarith⟩
  · rintro ⟨next, bounds, fires⟩
    refine ⟨next, bounds, ?_⟩
    rw [lifAdvance_current_change p dtUs potential current next]
    linarith

end
end Research.ActionChoice.MotorInput
