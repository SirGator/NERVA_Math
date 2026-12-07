import Mathlib

/-!
# Conservative two-agent consensus with external disturbance

Sources / inspiration: MATHLIB, SMALL-WORLD, COMPENSATION.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Emergence.ConservativeConsensus

def mix (α x y : ℝ) : ℝ × ℝ := ((1-α)*x+α*y,α*x+(1-α)*y)
theorem sum_preserved (α x y : ℝ) : (mix α x y).1+(mix α x y).2=x+y := by unfold mix; ring
theorem disagreement_multiplier (α x y : ℝ) : (mix α x y).1-(mix α x y).2=(1-2*α)*(x-y) := by unfold mix; ring
theorem half_mix_consensus (x y : ℝ) : (mix (1/2) x y).1=(mix (1/2) x y).2 := by unfold mix; ring
theorem equal_state_fixed (α x : ℝ) : mix α x x=(x,x) := by apply Prod.ext <;> unfold mix <;> ring
def ConsensusWithMemoryTarget (α : ℝ) : Prop := |1-2*α|<1 ∧ ∀ x y, (mix α x y).1+(mix α x y).2=x+y

end Knowledge.Emergence.ConservativeConsensus
