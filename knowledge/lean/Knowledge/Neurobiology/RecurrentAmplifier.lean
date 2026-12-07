import Mathlib

/-!
# Positive feedback and perturbation amplification in two steps

Sources / inspiration: MATHLIB, LINE-ATTRACTOR.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.RecurrentAmplifier

noncomputable section

def step (g u x : ℝ) := g*x+u
theorem two_step (g u x : ℝ) : step g u (step g u x)=g^2*x+(g+1)*u := by unfold step; ring
theorem equilibrium (g u : ℝ) (h : g≠1) : step g u (u/(1-g))=u/(1-g) := by
  unfold step; have hd : 1-g≠0 := by intro hz; apply h; linarith
  field_simp [hd]; ring
theorem perturbation_gain (g u x δ : ℝ) : step g u (x+δ)-step g u x=g*δ := by unfold step; ring

end

end Knowledge.Neurobiology.RecurrentAmplifier
