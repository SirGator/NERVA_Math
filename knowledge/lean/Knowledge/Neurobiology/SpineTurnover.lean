import Mathlib

/-!
# Structural turnover and preservation of function

Sources / inspiration: MATHLIB, ENGRAM, NERVA-DEFERRED.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Neurobiology.SpineTurnover

def total (a b : ℝ) : ℝ := a+b
def transfer (a b d : ℝ) : ℝ × ℝ := (a-d,b+d)
theorem transfer_conserves (a b d : ℝ) : total (transfer a b d).1 (transfer a b d).2 = total a b := by simp [transfer,total] <;> ring
theorem transfer_nonnegative (a b d : ℝ) (hd : 0 ≤ d) (ha : d ≤ a) (hb : 0 ≤ b) : 0 ≤ (transfer a b d).1 ∧ 0 ≤ (transfer a b d).2 := by simp [transfer]; constructor <;> linarith
theorem redistribution_can_change_output : ∃ a b d x y : ℝ, total (transfer a b d).1 (transfer a b d).2 = total a b ∧ (transfer a b d).1*x+(transfer a b d).2*y ≠ a*x+b*y := by
  refine ⟨1,0,1,1,0,transfer_conserves 1 0 1,?_⟩; norm_num [transfer]
def FunctionalTurnoverTarget (before after : S) (read : S → I → O) : Prop := ∀ i, read before i = read after i

end Knowledge.Neurobiology.SpineTurnover
