import Mathlib

/-!
# Separation and perturbation margins

Sources / inspiration: MATHLIB, HOPFIELD.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Mathematics.RobustMargins

def Margin (a b δ : ℝ) : Prop := δ ≤ a-b
def Perturbation (a a' ε : ℝ) : Prop := |a'-a| ≤ ε
theorem perturbed_margin (a b a' b' δ ε : ℝ) (h : Margin a b δ) (ha : Perturbation a a' ε) (hb : Perturbation b b' ε) : Margin a' b' (δ-2*ε) := by
  unfold Margin at *; unfold Perturbation at *; have ha' := (abs_le.mp ha).1; have hb' := (abs_le.mp hb).2; linarith
theorem robust_order (a b a' b' δ ε : ℝ) (h : Margin a b δ) (ha : Perturbation a a' ε) (hb : Perturbation b b' ε) (hδ : 2*ε < δ) : b' < a' := by have hm := perturbed_margin a b a' b' δ ε h ha hb; unfold Margin at hm; linarith
theorem threshold_robust (x x' θ ε : ℝ) (h : θ+ε < x) (hp : Perturbation x x' ε) : θ < x' := by unfold Perturbation at hp; linarith [(abs_le.mp hp).1]
theorem below_threshold_robust (x x' θ ε : ℝ) (h : x+ε < θ) (hp : Perturbation x x' ε) : x' < θ := by unfold Perturbation at hp; linarith [(abs_le.mp hp).2]
def RobustClassifierTarget (score : ℝ → ℝ) (θ δ ε : ℝ) : Prop := ∀ x x', |x-x'| ≤ ε → θ+δ ≤ score x → θ < score x'

end Knowledge.Mathematics.RobustMargins
