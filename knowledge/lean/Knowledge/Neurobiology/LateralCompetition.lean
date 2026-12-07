import Mathlib

/-!
# Lateral inhibition, common input and winner preservation

Sources / inspiration: MATHLIB, INHIBITION.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Neurobiology.LateralCompetition

def compete (a b k : ℝ) : ℝ × ℝ := (a-k*b,b-k*a)
theorem competition_difference (a b k : ℝ) : (compete a b k).1-(compete a b k).2 = (1+k)*(a-b) := by simp [compete]; ring
theorem winner_preserved (a b k : ℝ) (h : b < a) (hk : -1 < k) : (compete a b k).2 < (compete a b k).1 := by
  have he := competition_difference a b k; have hp := mul_pos (show 0 < 1+k by linarith) (sub_pos.mpr h); linarith
theorem common_suppression (a : ℝ) : compete a a 1 = (0,0) := by simp [compete]
def SoftWinnerTarget (x : I → ℝ) (y : I → ℝ) : Prop := ∀ i j, x j < x i → y j ≤ y i

end Knowledge.Neurobiology.LateralCompetition
