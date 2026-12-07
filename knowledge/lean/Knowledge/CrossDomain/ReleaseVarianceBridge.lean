import Mathlib
import Knowledge.Neurobiology.SynapticNoiseMoments
import Knowledge.Foundations.Locality

/-!
# Mean-response collisions distinguishable by trial variability

Sources / inspiration: MATHLIB, RELEASE-CODE.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.CrossDomain.ReleaseVarianceBridge

noncomputable section

open Knowledge.Neurobiology.SynapticNoiseMoments
open Knowledge.Foundations.Locality
theorem same_mean_different_variance : expectedRelease 1 1=expectedRelease (1/2) 2 ∧ variance 1 1≠variance (1/2) 2 := by
  norm_num [expectedRelease,variance_formula]
theorem mean_only_insufficient_for_variance : ¬FactorsThrough (fun p : ℝ × ℝ => expectedRelease p.1 p.2) (fun p => variance p.1 p.2) := by
  exact impossible_local_target _ _ (1,1) (1/2,2) same_mean_different_variance.1 same_mean_different_variance.2

end

end Knowledge.CrossDomain.ReleaseVarianceBridge
