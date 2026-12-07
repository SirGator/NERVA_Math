import Mathlib
import Knowledge.Neurobiology.SynapticResourceEquilibrium

/-!
# Resource recovery and history-dependent response differences

Sources / inspiration: MATHLIB, SHORTTERM, NERVA-HORIZON.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.CrossDomain.ResourceMemoryHorizon

noncomputable section

open Knowledge.Neurobiology.SynapticResourceEquilibrium
theorem full_recovery_erases_resource_difference (u x y : ℝ) : step u 1 x=step u 1 y := by rw [full_recovery,full_recovery]
theorem partial_recovery_retains_difference (u r x y : ℝ) (hu : u≠1) (hr : r≠1) (hxy : x≠y) : step u r x≠step u r y := by
  intro he; have h := difference_contract u r x y; rw [he,sub_self] at h
  have hz : (1-r)*(1-u)*(x-y)=0 := h.symm
  rcases mul_eq_zero.mp hz with h₁|h₂
  · rcases mul_eq_zero.mp h₁ with ha|hb
    · apply hr; linarith
    · apply hu; linarith
  · apply hxy; linarith

end

end Knowledge.CrossDomain.ResourceMemoryHorizon
