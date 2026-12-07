import Mathlib

/-!
# Access to observations does not imply ability to act

Sources / inspiration: MATHLIB, LEGG, GNWT.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Counterexamples.AccessAndControl

def fullyObserved (obs : S → O) : Prop := Function.Injective obs
def goalReachable (f : S → A → S) (s g : S) : Prop := ∃ a, f s a = g
theorem observed_uncontrollable : fullyObserved (id : Bool → Bool) ∧ ¬ goalReachable (fun (s : Bool) (_ : Unit) => s) false true := by
  constructor
  · intro a b h; exact h
  · rintro ⟨a,h⟩; contradiction
def AccessDoesNotImplyAgencyClaim (obs : S → O) (f : S → A → S) : Prop := fullyObserved obs → ∀ s g, goalReachable f s g

end Knowledge.Counterexamples.AccessAndControl
