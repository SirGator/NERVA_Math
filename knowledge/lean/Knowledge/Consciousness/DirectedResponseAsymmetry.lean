import Mathlib

/-!
# Different directed intervention effects in a two-component linear system

Sources / inspiration: MATHLIB, IIT, PCI.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Consciousness.DirectedResponseAsymmetry

noncomputable section

def step (a b c d x y : ℝ) : ℝ × ℝ := (a*x+b*y,c*x+d*y)
def influenceXY (a b c d x y δ : ℝ) := (step a b c d (x+δ) y).2-(step a b c d x y).2
def influenceYX (a b c d x y δ : ℝ) := (step a b c d x (y+δ)).1-(step a b c d x y).1
theorem xy_effect (a b c d x y δ : ℝ) : influenceXY a b c d x y δ=c*δ := by unfold influenceXY step; ring
theorem yx_effect (a b c d x y δ : ℝ) : influenceYX a b c d x y δ=b*δ := by unfold influenceYX step; ring
theorem one_way_effect (a c d x y δ : ℝ) (hc : c≠0) (hδ : δ≠0) : influenceXY a 0 c d x y δ≠0 ∧ influenceYX a 0 c d x y δ=0 := by
  rw [xy_effect,yx_effect]; exact ⟨mul_ne_zero hc hδ,zero_mul _⟩

end

end Knowledge.Consciousness.DirectedResponseAsymmetry
