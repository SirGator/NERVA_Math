import Mathlib

/-!
# Decision error under partial information, two alternatives

Sources / inspiration: MATHLIB, LEGG.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Intelligence.ValueOfInformation

noncomputable section

def utility (p a b : ℝ) : ℝ := p*a+(1-p)*b
theorem perfect_information_bound (p a b : ℝ) (hp : 0≤p) (hp' : p≤1) : utility p a b≤max a b := by
  unfold utility; nlinarith [mul_nonneg hp (sub_nonneg.mpr (le_max_left a b)),mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr (le_max_right a b))]
theorem symmetric_uncertainty (a b : ℝ) : utility (1/2) a b=(a+b)/2 := by unfold utility; ring
theorem perfect_information_gain (p : ℝ) (hp : 0≤p) (hp' : p≤1) : 0≤1-max p (1-p) := by have hm : max p (1-p)≤1 := max_le hp' (by linarith); linarith
def CostEffectiveQuery (before after cost : ℝ) : Prop := cost<after-before

end

end Knowledge.Intelligence.ValueOfInformation
