import Mathlib

/-!
# Adaptive stimulus centering and ambiguity of absolute signals

Sources / inspiration: MATHLIB, ADAPTIVE-CODE.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.AdaptiveCentering

noncomputable section

def centerStep (α μ x : ℝ) := μ+α*(x-μ)
def centered (μ x : ℝ) := x-μ
theorem offset_equivariance (α μ x k : ℝ) : centerStep α (μ+k) (x+k)=centerStep α μ x+k := by unfold centerStep; ring
theorem centered_shift_invariant (μ x k : ℝ) : centered (μ+k) (x+k)=centered μ x := by unfold centered; ring
theorem repeated_stimulus_residual (α μ x : ℝ) : centered (centerStep α μ x) x=(1-α)*centered μ x := by unfold centered centerStep; ring
theorem same_centered_distinct_input : centered 0 1=centered 2 3 ∧ (1:ℝ)≠3 := by norm_num [centered]

end

end Knowledge.Neurobiology.AdaptiveCentering
