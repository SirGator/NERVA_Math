import Mathlib

/-!
# Binary synergy and additive interaction contrasts

Sources / inspiration: MATHLIB, INFOMORPHIC.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.InformationInteractions

noncomputable section

def interaction (f : ℝ → ℝ → ℝ) : ℝ := f 1 1-f 1 0-f 0 1+f 0 0
theorem additive_zero (g h : ℝ → ℝ) : interaction (fun x y => g x+h y)=0 := by unfold interaction; ring
theorem bilinear_interaction (a b c d : ℝ) : interaction (fun x y => a*x+b*y+c*x*y+d)=c := by unfold interaction; ring
theorem nonzero_excludes_additive (f : ℝ → ℝ → ℝ) (h : interaction f≠0) : ¬ ∃ g k : ℝ → ℝ, ∀ x y, f x y=g x+k y := by
  rintro ⟨g,k,hg⟩; apply h; unfold interaction; rw [hg 1 1,hg 1 0,hg 0 1,hg 0 0]; ring
def xor (x y : Bool) : Bool := x != y
theorem xor_balanced_first (x : Bool) : xor x false ≠ xor x true := by cases x <;> decide
theorem xor_balanced_second (y : Bool) : xor false y ≠ xor true y := by cases y <;> decide

end

end Knowledge.Mathematics.InformationInteractions
