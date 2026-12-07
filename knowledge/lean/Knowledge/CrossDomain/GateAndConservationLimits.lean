import Mathlib
import Knowledge.Neurobiology.GatedConsolidationBalance

/-!
# Consolidation gate changes convergence but does not prevent external drift

Sources / inspiration: MATHLIB, BENNA, NERVA-HORIZON.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.CrossDomain.GateAndConservationLimits

noncomputable section

open Knowledge.Neurobiology.GatedConsolidationBalance
theorem conservation_not_invariant_under_learning (a b g w m u : ℝ) (hb : b≠0) (hu : u≠0) : b*(fast a g w m+u)+a*slow b g w m≠b*w+a*m := by
  intro he; have hh := impulse_changes_invariant a b g w m u; rw [he,sub_self] at hh; exact (mul_ne_zero hb hu) hh.symm
theorem gate_can_erase_difference (a b g w m : ℝ) (h : (a+b)*g=1) : fast a g w m=slow b g w m := by
  have hd := difference_step a b g w m; rw [h] at hd; linarith

end

end Knowledge.CrossDomain.GateAndConservationLimits
