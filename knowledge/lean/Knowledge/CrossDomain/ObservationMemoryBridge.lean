import Mathlib
import Knowledge.Foundations.ObservationRefinement
import Knowledge.ComputerScience.PersistentState
/-!
# Observation refinement, memory reset and local learnability

Sources / inspiration: MATHLIB, NERVA-COUPLING, NERVA-HORIZON.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.CrossDomain.ObservationMemoryBridge

open Knowledge.Foundations.ObservationRefinement
open Knowledge.ComputerScience.PersistentState
theorem durable_readout_sufficient (read : M → A) (target : State V M → A) (h : ∀ s, read s.durable = target s) : Solves State.durable target := ⟨read,h⟩
theorem reset_preserves_sufficient_target (read : M → A) (target : State V M → A) (h : ∀ s, read s.durable = target s) (v : V) (s : State V M) : target (reset v s) = target s := by rw [← h (reset v s),← h s]; rfl
theorem volatile_only_cannot_distinguish_reset (read : V → A) (v : V) (x y : State V M) : read (reset v x).volatile = read (reset v y).volatile := rfl
def ReadableDurableMemoryTarget (x y : State V M) (v : V) (read : State V M → A) : Prop := x.durable ≠ y.durable ∧ read (reset v x) ≠ read (reset v y)

end Knowledge.CrossDomain.ObservationMemoryBridge
