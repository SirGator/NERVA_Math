import Mathlib

/-!
# Reactivation changes decayed traces without implying learned semantics

Sources / inspiration: MATHLIB, ELIGIBILITY, REPLAY.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.EligibilityReactivation

def step (ρ cue e : ℝ) : ℝ := ρ*e+cue
theorem two_steps (ρ c₁ c₂ e : ℝ) : step ρ c₂ (step ρ c₁ e)=ρ^2*e+ρ*c₁+c₂ := by unfold step; ring
theorem replay_order_effect (ρ a b e : ℝ) : step ρ b (step ρ a e)-step ρ a (step ρ b e)=(1-ρ)*(b-a) := by unfold step; ring
theorem zero_trace_no_spontaneous_recovery (ρ : ℝ) : step ρ 0 0=0 := by simp [step]
theorem cue_restores_threshold (ρ cue e θ : ℝ) (h : θ-ρ*e≤cue) : θ ≤ step ρ cue e := by unfold step; linarith
def SelectiveReplayTarget (trace : I → ℝ) (target other : I) (δ : ℝ) : Prop := trace other+δ≤trace target

end Knowledge.Neurobiology.EligibilityReactivation
