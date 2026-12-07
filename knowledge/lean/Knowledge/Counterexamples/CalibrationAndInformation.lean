import Mathlib

/-!
# Perfect average prediction need not distinguish individual inputs

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Counterexamples.CalibrationAndInformation

noncomputable section

def target (b : Bool) : ℝ := if b then 1 else 0
def predictor (_ : Bool) : ℝ := 1/2
theorem mean_correct : (predictor true+predictor false)/2=(target true+target false)/2 := by norm_num [predictor,target]
theorem per_input_wrong : predictor true≠target true ∧ predictor false≠target false := by norm_num [predictor,target]

end

end Knowledge.Counterexamples.CalibrationAndInformation
