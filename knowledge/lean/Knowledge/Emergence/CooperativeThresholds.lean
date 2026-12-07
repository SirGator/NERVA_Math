import Mathlib

/-!
# Collective activation from individually subthreshold contributions

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Emergence.CooperativeThresholds

noncomputable section

def active (θ a b : ℝ) : Prop := θ≤a+b
theorem cooperative (θ a b : ℝ) (ha : a<θ) (hb : b<θ) (h : θ≤a+b) : ¬ active θ a 0 ∧ ¬ active θ 0 b ∧ active θ a b := by simp [active,not_le.mpr ha,not_le.mpr hb,h]
theorem inhibition_blocks (θ a b i : ℝ) (h : a+b-i<θ) : ¬ active θ a (b-i) := by unfold active; intro he; linarith

end

end Knowledge.Emergence.CooperativeThresholds
