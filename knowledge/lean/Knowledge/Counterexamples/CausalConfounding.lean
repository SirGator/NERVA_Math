import Mathlib

/-!
# Observationally identical systems with different interventions

Sources / inspiration: MATHLIB, EFFECTOME.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Counterexamples.CausalConfounding

def modelOne (x : Bool) : Bool × Bool := (x,x)
def modelTwo (x : Bool) : Bool × Bool := (x,x)
def interveneOne (x imposed : Bool) : Bool := imposed
def interveneTwo (x imposed : Bool) : Bool := x
theorem observational_equivalence : ∀ x, modelOne x = modelTwo x := fun _ => rfl
theorem intervention_difference : interveneOne false true ≠ interveneTwo false true := by decide
theorem no_observation_only_identification : ¬ ∃ predict : (Bool → Bool × Bool) → Bool, predict modelOne = interveneOne false true ∧ predict modelTwo = interveneTwo false true := by
  rintro ⟨p,h₁,h₂⟩; have hm : modelOne = modelTwo := rfl
  rw [hm,h₂] at h₁; exact intervention_difference h₁.symm

end Knowledge.Counterexamples.CausalConfounding
