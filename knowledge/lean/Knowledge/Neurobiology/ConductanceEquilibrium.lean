import Mathlib

/-!
# Weighted equilibrium potential of two passive conductances

Sources / inspiration: MATHLIB, NERVA-CORE.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Neurobiology.ConductanceEquilibrium

noncomputable section

def current (gE gI eE eI v : ℝ) := gE*(eE-v)+gI*(eI-v)
def equilibrium (gE gI eE eI : ℝ) := (gE*eE+gI*eI)/(gE+gI)
theorem current_at_equilibrium (gE gI eE eI : ℝ) (h : gE+gI≠0) : current gE gI eE eI (equilibrium gE gI eE eI)=0 := by
  unfold current equilibrium; field_simp [h] <;> ring
theorem voltage_difference_current (gE gI eE eI v w : ℝ) : current gE gI eE eI v-current gE gI eE eI w=-(gE+gI)*(v-w) := by unfold current; ring
theorem unique_equilibrium (gE gI eE eI v w : ℝ) (h : gE+gI≠0) (hv : current gE gI eE eI v=0) (hw : current gE gI eE eI w=0) : v=w := by
  have he := voltage_difference_current gE gI eE eI v w
  rw [hv,hw,sub_self] at he
  rcases mul_eq_zero.mp he.symm with hz|hz
  · exact False.elim (h (neg_eq_zero.mp hz))
  · linarith

end

end Knowledge.Neurobiology.ConductanceEquilibrium
