import Mathlib

/-!
# Explicit finite countermodels for common inference mistakes

Sources / inspiration: MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Counterexamples.MechanismLimits

def stableToggle (x : Bool) : Bool := !x
def constantRead (_ : Bool) : Nat := 0
def identityRead (x : Bool) : Bool := x
def sameRateA : List Nat := [1,0,1,0]
def sameRateB : List Nat := [1,1,0,0]
def hiddenFlip (x : Bool × Bool) : Bool × Bool := (x.1,!x.2)
def oneBitRead (x : Bool × Bool) : Bool := x.1

theorem toggle_no_fixed (x : Bool) : stableToggle x ≠ x := by cases x <;> decide
theorem toggle_period_two (x : Bool) : stableToggle (stableToggle x) = x := by cases x <;> decide
theorem bounded_does_not_imply_fixed : ∃ f : Bool → Bool, ∀ x, f x ≠ x := ⟨stableToggle,toggle_no_fixed⟩
theorem equal_count_different_sequence : sameRateA.sum = sameRateB.sum ∧ sameRateA ≠ sameRateB := by decide
theorem hidden_dynamics_invisible (x : Bool × Bool) : oneBitRead (hiddenFlip x) = oneBitRead x := rfl
theorem hidden_dynamics_not_static (x : Bool × Bool) : hiddenFlip x ≠ x := by rcases x with ⟨a,b⟩; cases b <;> cases a <;> decide
theorem identical_observation_distinct_state : ∃ a b : Bool, a ≠ b ∧ constantRead a = constantRead b := ⟨false,true,by decide,rfl⟩
theorem access_not_use : ∃ f : Bool → Option Bool → Bool, ∀ s v, f s (some v) = f s none := ⟨fun s _ => s,by intros; rfl⟩

end Knowledge.Counterexamples.MechanismLimits
