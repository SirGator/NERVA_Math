import Mathlib

/-!
# Credit assignment through independent and shared scalar losses

Sources / inspiration: MATHLIB, NERVA-COUPLING.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.DiagonalCredit

noncomputable section

def loss (x y a b c : ℝ) := (x-a)^2+(y-b)^2+c*x*y
def effectA (x y a b c δ : ℝ) := loss (x+δ) y a b c-loss x y a b c
theorem update_effect (x y a b c δ : ℝ) : effectA x y a b c δ=2*δ*(x-a)+δ^2+c*δ*y := by unfold effectA loss; ring
theorem cross_coupling (x y z a b c δ : ℝ) : effectA x y a b c δ-effectA x z a b c δ=c*δ*(y-z) := by rw [update_effect,update_effect]; ring
theorem decoupled (x y z a b δ : ℝ) : effectA x y a b 0 δ=effectA x z a b 0 δ := by rw [update_effect,update_effect]; ring

end

end Knowledge.ArtificialIntelligence.DiagonalCredit
