import Mathlib

/-!
# Nearest prototype robustness from metric triangle inequalities

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.PrototypeSeparation

noncomputable section

def Correct [MetricSpace X] (a b x : X) : Prop := dist x a < dist x b
theorem robust_nearest [MetricSpace X] (a b x : X) (r : ℝ) (hx : dist x a≤r) (hsep : 2*r<dist a b) : Correct a b x := by
  have ht := dist_triangle a x b
  rw [dist_comm a x] at ht
  unfold Correct; linarith
theorem disjoint_balls [MetricSpace X] (a b x : X) (r s : ℝ) (ha : dist x a≤r) (hb : dist x b ≤ s) (h : r+s<dist a b) : False := by
  have ht := dist_triangle a x b; rw [dist_comm a x] at ht; linarith

end

end Knowledge.ArtificialIntelligence.PrototypeSeparation
