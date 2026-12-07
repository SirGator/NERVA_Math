import Mathlib

/-!
# Boundedness, synchrony and causal dependence do not imply learning

Sources / inspiration: MATHLIB, NERVA-FRAME, COGITATE.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Counterexamples.ProxyFailures

def boundedOscillator (x : Bool) : Bool := !x
def synchronous (x : Bool) : Bool × Bool := (x,x)
def readConstant (_ : Bool) : ℕ := 0
def storeIdentity (x : Bool) : Bool := x
theorem oscillation_no_fixed_point (x : Bool) : boundedOscillator x≠x := by cases x <;> decide
theorem oscillator_period_two (x : Bool) : boundedOscillator (boundedOscillator x)=x := by cases x <;> rfl
theorem synchrony_has_no_independent_pair : ¬ ∃ x, synchronous x=(true,false) := by rintro ⟨x,h⟩; cases x <;> simp [synchronous] at h
theorem constant_readout_hides_state : storeIdentity true≠storeIdentity false ∧ readConstant (storeIdentity true)=readConstant (storeIdentity false) := by decide

end Knowledge.Counterexamples.ProxyFailures
