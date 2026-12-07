import Mathlib

/-!
# Perturbational reach distinct from integration and experience

Sources / inspiration: MATHLIB, PCI, IIT.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Consciousness.PerturbationPropagation

def affected [DecidableEq V] [Fintype I] (x y : I → V) : Finset I := Finset.univ.filter (fun i => x i ≠ y i)
theorem affected_self [DecidableEq V] [Fintype I] (x : I → V) : affected x x = ∅ := by simp [affected]
theorem affected_member [DecidableEq V] [Fintype I] (x y : I → V) (i : I) : i ∈ affected x y ↔ x i ≠ y i := by simp [affected]
theorem affected_symm [DecidableEq V] [Fintype I] (x y : I → V) : affected x y = affected y x := by ext i; simp [affected,ne_comm]
def Broadcast (f : Bool → I → Bool) : Prop := ∀ i, f false i ≠ f true i
theorem copy_broadcast : Broadcast (fun b (_ : I) => b) := by intro i; decide
def PerturbationRichnessTarget (f : S → I → S) (read : S → O) : Prop := ∀ s i j, i ≠ j → read (f s i) ≠ read (f s j)

end Knowledge.Consciousness.PerturbationPropagation
