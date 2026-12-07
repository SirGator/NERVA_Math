import Mathlib

/-!
# Self-generated targets and local prediction ambiguity

Sources / inspiration: MATHLIB, NERVA-FRAME, CAUSALSTATE.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.ArtificialIntelligence.TeacherFreePrediction

def error (prediction actual : ℝ) : ℝ := (prediction-actual)^2
def update (η p y : ℝ) : ℝ := p+η*(y-p)
theorem error_nonnegative (p y : ℝ) : 0 ≤ error p y := sq_nonneg _
theorem update_residual (η p y : ℝ) : update η p y-y = (1-η)*(p-y) := by unfold update; ring
theorem error_after_update (η p y : ℝ) : error (update η p y) y = (1-η)^2*error p y := by unfold error; rw [update_residual]; ring
theorem update_exact (p y : ℝ) : update 1 p y = y := by unfold update; ring
def EndogenousTarget (state : S) (predict : S → ℝ) (nextSense : S → ℝ) : Prop := predict state = nextSense state

end Knowledge.ArtificialIntelligence.TeacherFreePrediction
