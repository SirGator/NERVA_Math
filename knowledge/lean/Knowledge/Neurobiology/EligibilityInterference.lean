import Mathlib

/-!
# Eligibility traces and delayed nonspecific modulation

Sources / inspiration: MATHLIB, ELIGIBILITY, NERVA-COUPLING.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.EligibilityInterference

noncomputable section

def trace (ρ e pre post : ℝ) : ℝ := ρ*e+pre*post
def update (η m e : ℝ) : ℝ := η*m*e
theorem inactive_tag_protected (η m : ℝ) : update η m 0=0 := by simp [update]
theorem no_modulator (η e : ℝ) : update η 0 e=0 := by simp [update]
theorem residual_crosstalk (η m ρ e : ℝ) (h : η*m*ρ*e≠0) : update η m (trace ρ e 0 0)≠0 := by simpa [trace,update,mul_assoc] using h
theorem relative_update (η m e₁ e₂ : ℝ) : update η m e₁-update η m e₂=η*m*(e₁-e₂) := by unfold update; ring

end

end Knowledge.Neurobiology.EligibilityInterference
