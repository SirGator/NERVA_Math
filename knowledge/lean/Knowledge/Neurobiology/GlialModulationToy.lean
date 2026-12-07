import Mathlib

/-!
# Spatially shared modulation and synapse-specific eligibility

Sources / inspiration: MATHLIB, ELIGIBILITY, NERVA-COUPLING.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Neurobiology.GlialModulationToy

def update (w e m : ℝ) : ℝ := w+e*m
theorem inactive_tag_protected (w m : ℝ) : update w 0 m = w := by simp [update]
theorem shared_modulation_different_tags (w e f m : ℝ) : update w e m-update w f m = (e-f)*m := by unfold update; ring
theorem shared_modulation_not_identical_update (w e f m : ℝ) (h : e ≠ f) (hm : m ≠ 0) : update w e m ≠ update w f m := by
  intro he; have h0 := shared_modulation_different_tags w e f m; rw [he,sub_self] at h0; exact (mul_ne_zero (sub_ne_zero.mpr h) hm) h0.symm
def LocalModulationTarget (tag : I → ℝ) (gate : I → ℝ) (w w' : I → ℝ) : Prop := ∀ i, w' i = update (w i) (tag i) (gate i)

end Knowledge.Neurobiology.GlialModulationToy
