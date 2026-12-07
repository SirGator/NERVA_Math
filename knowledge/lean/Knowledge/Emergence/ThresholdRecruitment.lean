import Mathlib

/-!
# Cooperative recruitment from individually insufficient inputs

Sources / inspiration: MATHLIB, AVALANCHES, INHIBITION.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Emergence.ThresholdRecruitment

def Recruited (θ base a b : ℝ) : Prop := θ≤base+a+b
def Cooperative (θ base a b : ℝ) : Prop := ¬ Recruited θ base a 0 ∧ ¬ Recruited θ base 0 b ∧ Recruited θ base a b
theorem cooperative_example : Cooperative 1 0 (3/5) (3/5) := by norm_num [Cooperative,Recruited]
theorem cooperation_requires_positive (θ base a b : ℝ) (h : Cooperative θ base a b) : 0<a ∧ 0<b := by obtain ⟨ha,hb,hab⟩ := h; unfold Recruited at *; push_neg at ha hb; constructor <;> linarith
theorem stronger_baseline_recruits (θ base base' a b : ℝ) (h : base≤base') (hr : Recruited θ base a b) : Recruited θ base' a b := by unfold Recruited at *; linarith
def ContextualRecruitmentTarget (input : H → ℝ) (θ base : ℝ) : Prop := ∃ a b, Cooperative θ base (input a) (input b)

end Knowledge.Emergence.ThresholdRecruitment
