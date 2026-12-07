import Mathlib

/-!
# Threshold-based excitability allocation and its confounds

Sources / inspiration: MATHLIB, ENGRAM, COMPENSATION.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.EngramAllocation

def score (input excitability inhibition : ℝ) : ℝ := input+excitability-inhibition
def Allocated (θ input excitability inhibition : ℝ) : Prop := θ ≤ score input excitability inhibition
theorem compensation_invariant (θ i e h c : ℝ) : Allocated θ i (e+c) (h+c) ↔ Allocated θ i e h := by unfold Allocated score; constructor <;> intro h₀ <;> linarith
theorem excitability_monotone (θ i e e' h : ℝ) (he : e ≤ e') (ha : Allocated θ i e h) : Allocated θ i e' h := by unfold Allocated score at *; linarith
theorem inhibition_blocks (θ i e h : ℝ) (hi : i+e-θ<h) : ¬ Allocated θ i e h := by unfold Allocated score; linarith
theorem input_excitability_alias (i e h d : ℝ) : score (i+d) (e-d) h=score i e h := by unfold score; ring
def ExperienceSpecificAllocationTarget (encode : H → I → Prop) (a b : H) : Prop := ∃ i, encode a i ∧ ¬ encode b i

end Knowledge.Neurobiology.EngramAllocation
