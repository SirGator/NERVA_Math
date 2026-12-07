import Mathlib

/-!
# Pairwise release correlations alter coincidence without altering marginals

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.CorrelatedRelease

noncomputable section

structure JointRelease where
  both : ℝ
  firstOnly : ℝ
  secondOnly : ℝ
  neither : ℝ
  nonneg : 0≤both ∧ 0≤firstOnly ∧ 0 ≤ secondOnly ∧ 0≤neither
  normalized : both+firstOnly+secondOnly+neither=1
def marginalA (j : JointRelease) := j.both+j.firstOnly
def marginalB (j : JointRelease) := j.both+j.secondOnly
def covariance (j : JointRelease) := j.both-marginalA j*marginalB j
theorem coincidence_upperA (j : JointRelease) : j.both ≤ marginalA j := by unfold marginalA; linarith [j.nonneg.2.1]
theorem coincidence_lower (j : JointRelease) : marginalA j+marginalB j-1≤j.both := by unfold marginalA marginalB; linarith [j.normalized,j.nonneg.2.2.2]
theorem zero_covariance_iff (j : JointRelease) : covariance j=0 ↔ j.both=marginalA j*marginalB j := by unfold covariance; exact sub_eq_zero

end

end Knowledge.Neurobiology.CorrelatedRelease
