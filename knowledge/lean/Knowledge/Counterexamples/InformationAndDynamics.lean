import Mathlib

/-!
# Explicit countermodels for overstrong interdisciplinary claims

Sources / inspiration: MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Counterexamples.InformationAndDynamics

def coupledStep (p : Bool × Bool) : Bool × Bool := (p.2,p.1)
def constantStep (_ : Bool) : Bool := false
def identityStep (b : Bool) : Bool := b
def xorRead (a b : Bool) : Bool := a != b
theorem recurrence_no_discrimination : constantStep true=constantStep false := rfl
theorem bijective_no_change (b : Bool) : identityStep b=b := rfl
theorem pair_has_cross_dependence : (coupledStep (false,true)).1≠(coupledStep (false,false)).1 := by decide
theorem xor_not_first_only : ¬ ∃ f : Bool → Bool, ∀ a b, f a=xorRead a b := by rintro ⟨f,h⟩; have h1:=h false false; have h2:=h false true; simp [xorRead] at h1 h2; simp_all
theorem same_count_different_sequence : ([true,false,true,false].filter id).length=([true,true,false,false].filter id).length ∧ [true,false,true,false]≠[true,true,false,false] := by decide

end Knowledge.Counterexamples.InformationAndDynamics
