import Mathlib

/-!
# Conserved aggregate may lose the original distribution after averaging

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Counterexamples.ConservationWithoutRecall

noncomputable section

def average (x : ℝ × ℝ) : ℝ × ℝ := ((x.1+x.2)/2,(x.1+x.2)/2)
theorem sum_conserved (x : ℝ × ℝ) : (average x).1+(average x).2=x.1+x.2 := by unfold average; ring
theorem original_not_recoverable : ¬ Function.Injective average := by
  intro h; have he : (0,1 : ℝ × ℝ)=(1,0) := h (by norm_num [average]); norm_num at he

end

end Knowledge.Counterexamples.ConservationWithoutRecall
