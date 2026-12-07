import Mathlib

/-!
# Conductance-like inhibition separates drive and gain

Sources / inspiration: MATHLIB, INHIBITION.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Neurobiology.ShuntingInhibition

noncomputable def response (exc inh leak : ℝ) : ℝ := exc/(leak+inh)
theorem no_exc_no_response (i l : ℝ) : response 0 i l = 0 := by simp [response]
theorem inhibition_weakens (e i j l : ℝ) (he : 0 ≤ e) (h : 0 < l+i) (hij : i ≤ j) : response e j l ≤ response e i l := by
  have hj : 0 < l+j := by linarith
  unfold response; apply (div_le_div_iff₀ hj h).2; nlinarith [mul_nonneg he (sub_nonneg.mpr hij)]
theorem gain_ratio (e i l : ℝ) (hl : l ≠ 0) (h : l+i ≠ 0) : response e i l = response e 0 l * (l/(l+i)) := by unfold response; rw [add_zero]; field_simp
def ShuntingSelectivityTarget (signal distractor i l δ : ℝ) : Prop := δ ≤ response signal i l-response distractor i l

end Knowledge.Neurobiology.ShuntingInhibition
