import Mathlib
import Knowledge.Neurobiology.CoincidenceWithJitter

/-!
# Timing jitter and causal threshold robustness

Sources / inspiration: MATHLIB, POLYCHRONY, NERVA-CORE.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.TimingMarginBridge

open Knowledge.Neurobiology.CoincidenceWithJitter
theorem uniform_jitter_tolerance (w t₁ t₂ δ : ℝ) (h : |t₁-t₂|+2*δ≤w) : TimingToleranceTarget w t₁ t₂ δ := by
  intro e₁ e₂ he₁ he₂; apply robust_coincidence; linarith
theorem common_clock_shift_never_changes_decision (w t₁ t₂ offset : ℝ) : Coincident w (t₁+offset) (t₂+offset) ↔ Coincident w t₁ t₂ := shared_jitter_invariant _ _ _ _
theorem exact_boundary_not_robust : ¬ TimingToleranceTarget 1 1 0 1 := by intro h; have hp := h 1 0 (by norm_num) (by norm_num); norm_num [Coincident] at hp
def TemporalSeparationTarget (w a₁ a₂ b₁ b₂ δ : ℝ) : Prop := TimingToleranceTarget w a₁ a₂ δ ∧ ∀ e₁ e₂, |e₁|≤δ → |e₂|≤δ → ¬ Coincident w (b₁+e₁) (b₂+e₂)

end Knowledge.CrossDomain.TimingMarginBridge
