import Mathlib
import Knowledge.ArtificialIntelligence.ReservoirSeparation

/-!
# Separation does not guarantee success of a fixed native readout

Sources / inspiration: MATHLIB, LIQUID-STATE, NERVA-FRAME.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Counterexamples.SeparationWithoutReadout

noncomputable section

open Knowledge.ArtificialIntelligence.ReservoirSeparation
theorem identity_separates_but_constant_fails : Separates (id : Bool → Bool) id ∧ ¬ExactReadout (id : Bool → Bool) id (fun _ => false) := by
  constructor
  · intro a b h; exact h
  · intro h; have hh := h true; simp at hh

end

end Knowledge.Counterexamples.SeparationWithoutReadout
