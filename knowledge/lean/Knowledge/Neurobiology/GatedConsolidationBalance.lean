import Mathlib

/-!
# Selective consolidation and conserved mass under balanced exchange

Sources / inspiration: MATHLIB, BENNA, TAGGING.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.GatedConsolidationBalance

noncomputable section

def fast (a g w m : ℝ) := w-a*g*(w-m)
def slow (b g w m : ℝ) := m+b*g*(w-m)
theorem gated_conservation (a b g w m : ℝ) : b*fast a g w m+a*slow b g w m=b*w+a*m := by unfold fast slow; ring
theorem gate_closed (a b w m : ℝ) : fast a 0 w m=w ∧ slow b 0 w m=m := by simp [fast,slow]
theorem difference_step (a b g w m : ℝ) : fast a g w m-slow b g w m=(1-(a+b)*g)*(w-m) := by unfold fast slow; ring
theorem impulse_changes_invariant (a b g w m u : ℝ) : b*(fast a g w m+u)+a*slow b g w m-(b*w+a*m)=b*u := by unfold fast slow; ring

end

end Knowledge.Neurobiology.GatedConsolidationBalance
