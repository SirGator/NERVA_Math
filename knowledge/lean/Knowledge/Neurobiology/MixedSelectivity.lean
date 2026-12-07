import Mathlib

/-!
# Additive versus conjunctive neural tuning

Sources / inspiration: MATHLIB, MIXED-SELECTIVITY.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.MixedSelectivity

noncomputable section

def tuning (a b c d x y : ℝ) : ℝ := a*x+b*y+c*x*y+d
theorem baseline (a b c d : ℝ) : tuning a b c d 0 0=d := by simp [tuning]
theorem contextual_gain (a b c d y : ℝ) : tuning a b c d 1 y-tuning a b c d 0 y=a+c*y := by unfold tuning; ring
theorem mixed_difference (a b c d : ℝ) : tuning a b c d 1 1-tuning a b c d 1 0-tuning a b c d 0 1+tuning a b c d 0 0=c := by unfold tuning; ring
theorem selective_reversal (a b c d : ℝ) (ha : 0<a) (hc : a+c<0) : tuning a b c d 0 0<tuning a b c d 1 0 ∧ tuning a b c d 1 1<tuning a b c d 0 1 := by unfold tuning; constructor <;> nlinarith

end

end Knowledge.Neurobiology.MixedSelectivity
