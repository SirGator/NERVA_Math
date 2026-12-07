import Mathlib

/-!
# Improved activity metric need not improve selective recall

Sources / inspiration: MATHLIB, NERVA-DEFERRED.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Counterexamples.FunctionalMetricLimits

noncomputable section

def contrast (a b : ℝ) : ℝ := a-b
def activity (a b : ℝ) : ℝ := a+b
theorem increased_activity_worse_contrast : activity 2 3>activity 1 0 ∧ contrast 2 3<contrast 1 0 := by norm_num [activity,contrast]
theorem same_activity_opposite_selectivity : activity 3 1=activity 1 3 ∧ contrast 3 1>0 ∧ contrast 1 3<0 := by norm_num [activity,contrast]
theorem positive_target_not_specific : 0<(2:ℝ) ∧ contrast 2 2=0 := by norm_num [contrast]

end

end Knowledge.Counterexamples.FunctionalMetricLimits
