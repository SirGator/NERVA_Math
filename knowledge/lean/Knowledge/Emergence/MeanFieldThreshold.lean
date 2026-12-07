import Mathlib

/-!
# Collective activation from subthreshold components

Sources / inspiration: MATHLIB, AVALANCHES.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Emergence.MeanFieldThreshold

noncomputable section

def activated (θ x : ℝ) : Prop := θ≤x
def collective (θ a b : ℝ) : Prop := activated θ (a+b)
theorem two_subthreshold_collective : ¬ activated 1 (3/5) ∧ ¬ activated 1 (3/5) ∧ collective 1 (3/5) (3/5) := by norm_num [activated,collective]
theorem one_sufficient (θ a b : ℝ) (ha : activated θ a) (hb : 0≤b) : collective θ a b := by unfold collective activated at *; linarith
theorem inhibition_blocks (θ a b : ℝ) (h : a+b<θ) : ¬ collective θ a b := by exact not_le.mpr h

end

end Knowledge.Emergence.MeanFieldThreshold
