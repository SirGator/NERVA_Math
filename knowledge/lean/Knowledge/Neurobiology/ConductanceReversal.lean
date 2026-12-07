import Mathlib

/-!
# Reversal potentials and sign-dependent synaptic effects

Sources / inspiration: MATHLIB, DENDRITES, INHIBITION.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.ConductanceReversal

noncomputable section

def current (g reversal v : ℝ) : ℝ := g*(reversal-v)
theorem at_reversal (g v : ℝ) : current g v v=0 := by simp [current]
theorem depolarizing (g e v : ℝ) (hg : 0<g) (h : v<e) : 0<current g e v := mul_pos hg (sub_pos.mpr h)
theorem hyperpolarizing (g e v : ℝ) (hg : 0<g) (h : e<v) : current g e v<0 := mul_neg_of_pos_of_neg hg (sub_neg.mpr h)
theorem conductance_sum (g h e v : ℝ) : current (g+h) e v=current g e v+current h e v := by unfold current; ring
theorem voltage_change (g e v dv : ℝ) : current g e (v+dv)-current g e v= -g*dv := by unfold current; ring

end

end Knowledge.Neurobiology.ConductanceReversal
