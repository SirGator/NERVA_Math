import Mathlib
import Knowledge.Neurobiology.EligibilityInterference

/-!
# A shared modulator cannot select between identical nonzero eligibility traces

Sources / inspiration: MATHLIB, ELIGIBILITY, NERVA-COUPLING.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.EligibilityModulationBridge

noncomputable section

open Knowledge.Neurobiology.EligibilityInterference
theorem equal_traces_equal_updates (η m e₁ e₂ : ℝ) (h : e₁=e₂) : update η m e₁=update η m e₂ := by rw [h]
theorem impossible_selective_modulation (η e : ℝ) : ¬ ∃ m : ℝ, update η m e>0 ∧ update η m e=0 := by rintro ⟨m,hp,hz⟩; linarith
theorem zero_trace_selectivity (η m e : ℝ) (hη : 0<η) (hm : 0<m) (he : 0<e) : 0<update η m e ∧ update η m 0=0 := by exact ⟨mul_pos (mul_pos hη hm) he,inactive_tag_protected η m⟩
def EndogenousEligibilitySeparationTarget (trace : H → I → ℝ) (a b : H) (i : I) : Prop := trace a i>0 ∧ trace b i=0

end

end Knowledge.CrossDomain.EligibilityModulationBridge
