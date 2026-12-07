import Mathlib

/-!
# Covariance under affine transformation and common signals

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Mathematics.CovarianceIdentities

def covariance (ex ey exy : ℝ) : ℝ := exy-ex*ey
def variance (ex ex2 : ℝ) : ℝ := covariance ex ex ex2
theorem cov_translation (x y xy a b : ℝ) : covariance (x+a) (y+b) (xy+a*y+b*x+a*b) = covariance x y xy := by unfold covariance; ring
theorem cov_scaling (x y xy a b : ℝ) : covariance (a*x) (b*y) (a*b*xy) = a*b*covariance x y xy := by unfold covariance; ring
theorem variance_scaling (x x2 a : ℝ) : variance (a*x) (a^2*x2) = a^2*variance x x2 := by unfold variance covariance; ring
theorem common_signal_covariance (v : ℝ) (hv : 0 < v) : 0 < covariance 0 0 v := by simpa [covariance] using hv
def CausalFromCovarianceClaim (cov causal : ℝ) : Prop := 0 < cov → 0 < causal

end Knowledge.Mathematics.CovarianceIdentities
