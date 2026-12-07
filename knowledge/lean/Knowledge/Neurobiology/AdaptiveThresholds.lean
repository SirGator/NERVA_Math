import Mathlib

/-!
# Activity-dependent threshold adaptation and fixed points

Sources / inspiration: MATHLIB, ZENKE, NERVA-CORE.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.AdaptiveThresholds

def thresholdStep (η θ rate target : ℝ) : ℝ := θ+η*(rate-target)
def rateStep (β rate input : ℝ) : ℝ := (1-β)*rate+β*input
def rateError (rate target : ℝ) : ℝ := rate-target
theorem equilibrium_threshold (η θ target : ℝ) : thresholdStep η θ target target=θ := by simp [thresholdStep]
theorem above_target_raises (η θ rate target : ℝ) (hη : 0<η) (hr : target<rate) : θ<thresholdStep η θ rate target := by unfold thresholdStep; linarith [mul_pos hη (sub_pos.mpr hr)]
theorem below_target_lowers (η θ rate target : ℝ) (hη : 0<η) (hr : rate<target) : thresholdStep η θ rate target<θ := by unfold thresholdStep; linarith [mul_neg_of_pos_of_neg hη (sub_neg.mpr hr)]
theorem rate_error_decay (β rate input : ℝ) : rateStep β rate input-input=(1-β)*(rate-input) := by unfold rateStep; ring
theorem no_adaptation_at_zero_rate (θ rate target : ℝ) : thresholdStep 0 θ rate target=θ := by simp [thresholdStep]
def StableHomeostaticLoopTarget (f : ℝ → ℝ) (η θ : ℝ) (target : ℝ) : Prop := ∃ θstar, f θstar=target ∧ θstar=thresholdStep η θstar (f θstar) target

end Knowledge.Neurobiology.AdaptiveThresholds
