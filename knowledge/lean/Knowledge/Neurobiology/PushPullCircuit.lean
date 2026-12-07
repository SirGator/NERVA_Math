import Mathlib

/-!
# Opponent responses with saturation and shared baseline

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.PushPullCircuit

noncomputable section

def pos (x : ℝ) := max 0 x
def opponent (x : ℝ) := pos x-pos (-x)
def activity (x : ℝ) := pos x+pos (-x)
theorem signed_recovery (x : ℝ) : opponent x=x := by
  unfold opponent pos; by_cases h : 0≤x
  · rw [max_eq_right h,max_eq_left (by linarith : -x≤0)]; ring
  · have hn : x≤0 := le_of_lt (lt_of_not_ge h); rw [max_eq_left hn,max_eq_right (by linarith : 0≤ -x)]; ring
theorem unsigned_activity (x : ℝ) : activity x=|x| := by
  unfold activity pos; by_cases h : 0≤x
  · rw [max_eq_right h,max_eq_left (by linarith : -x≤0),abs_of_nonneg h]; ring
  · have hn : x≤0 := le_of_lt (lt_of_not_ge h); rw [max_eq_left hn,max_eq_right (by linarith : 0≤ -x),abs_of_nonpos hn]; ring

end

end Knowledge.Neurobiology.PushPullCircuit
