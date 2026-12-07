import Mathlib
import Knowledge.Foundations.InterventionIdentification
import Knowledge.Intelligence.ActiveIdentification

/-!
# Intervention separability implies a probe for competing hypotheses

Sources / inspiration: MATHLIB, ANGLUIN, NERVA-FRAME.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.QueryLearningBridge

noncomputable section

open Knowledge.Foundations.InterventionIdentification
open Knowledge.Intelligence.ActiveIdentification
theorem full_identification_implies_probe (m : H → A → O) (T : Set A) (hi : Identifies m T) (h k : H) (hne : h≠k) : ∃ a∈T, resolves m a h k := by exact distinguishable_pair_necessary m T hi h k hne
theorem ambiguity_survives_without_probe (m : H → A → O) (T : Set A) (h k : H) (hne : h≠k) (ha : Agreement m T h k) : ¬ Identifies m T := by intro hi; exact hne (hi h k ha)

end

end Knowledge.CrossDomain.QueryLearningBridge
