import Mathlib.Data.Fintype.Card

/-! # Reserved ports in a population with persistent neuron IDs -/

namespace NERVA.Development

/-- Each reserved port has a distinct, present neuron. The port type may
combine several populations of different sizes. -/
theorem port_budget {P N : Type} [Fintype P] (port : P ↪ N) (active : Finset N)
    (assigned : ∀ p, port p ∈ active) : Fintype.card P ≤ active.card := by
  let live : P ↪ ↥active :=
    ⟨fun p => ⟨port p, assigned p⟩, fun _ _ e => port.injective (congrArg Subtype.val e)⟩
  simpa using Fintype.card_le_of_embedding live

end NERVA.Development
