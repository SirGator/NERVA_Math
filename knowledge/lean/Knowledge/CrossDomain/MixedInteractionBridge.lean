import Mathlib
import Knowledge.Neurobiology.MixedSelectivity
import Knowledge.Mathematics.InformationInteractions

/-!
# A mixed-selectivity unit realizes nonadditive response contrast

Sources / inspiration: MATHLIB, MIXED-SELECTIVITY, INFOMORPHIC.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.MixedInteractionBridge

noncomputable section

open Knowledge.Neurobiology.MixedSelectivity
open Knowledge.Mathematics.InformationInteractions
theorem mixed_is_interaction (a b c d : ℝ) : interaction (tuning a b c d)=c := by exact mixed_difference a b c d
theorem nonzero_mixed_not_additive (a b c d : ℝ) (h : c≠0) : ¬ ∃ g k : ℝ → ℝ, ∀ x y, tuning a b c d x y=g x+k y := by apply nonzero_excludes_additive; rw [mixed_is_interaction]; exact h

end

end Knowledge.CrossDomain.MixedInteractionBridge
