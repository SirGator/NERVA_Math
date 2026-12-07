import Mathlib

/-!
# Two intervention axes and linear dependence of observed effects

Sources / inspiration: MATHLIB, PCI, IIT.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Consciousness.InterventionResponseRankToy

noncomputable section

def response (a b c d x y : ℝ) : ℝ × ℝ := (a*x+b*y,c*x+d*y)
def determinant (a b c d : ℝ) := a*d-b*c
theorem dependent_response (a b c d : ℝ) (h : determinant a b c d=0) : response a b c d b (-a)=(0,0) := by
  unfold response determinant at *; apply Prod.ext <;> simp <;> nlinarith
theorem invertible_response (a b c d : ℝ) (h : determinant a b c d≠0) (x y : ℝ) (hz : response a b c d x y=(0,0)) : x=0 ∧ y=0 := by
  have h1 := congrArg Prod.fst hz; have h2 := congrArg Prod.snd hz
  change a*x+b*y=0 at h1; change c*x+d*y=0 at h2
  have hx : determinant a b c d*x=0 := by unfold determinant; linear_combination d*h1-b*h2
  have hy : determinant a b c d*y=0 := by unfold determinant; linear_combination a*h2-c*h1
  exact ⟨(mul_eq_zero.mp hx).resolve_left h,(mul_eq_zero.mp hy).resolve_left h⟩

end

end Knowledge.Consciousness.InterventionResponseRankToy
