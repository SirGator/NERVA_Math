import Mathlib

/-!
# Triangular linear dynamics can amplify despite vanishing eigenmodes

Sources / inspiration: MATHLIB, FEEDMEM.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.NonNormalTransient

noncomputable section

def step (a b : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := (a*s.1+b*s.2,a*s.2)
def energy (s : ℝ × ℝ) : ℝ := s.1^2+s.2^2
theorem initial_amplification (a b : ℝ) (h : 1 < a^2+b^2) : energy (1* (0:ℝ),1) < energy (step a b (0,1)) := by simp [energy,step]; nlinarith
theorem nilpotent_two_steps (b : ℝ) (s : ℝ × ℝ) : step 0 b (step 0 b s) = (0,0) := by simp [step]
theorem stable_but_transient : energy (step 0 2 (0,1)) > energy (0,1) ∧ step 0 2 (step 0 2 (0,1)) = (0,0) := by constructor <;> norm_num [energy,step]

end

end Knowledge.Mathematics.NonNormalTransient
