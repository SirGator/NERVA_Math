import Mathlib

/-!
# Perfect preservation can prevent acquisition

Sources / inspiration: MATHLIB, PLASTICITY, NERVA-HORIZON.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Counterexamples.PreservationAndPlasticity

def Frozen (f : S → U → S) : Prop := ∀ s u, f s u = s
def Acquires (f : S → U → S) (m : S → M) : Prop := ∃ s u, m (f s u) ≠ m s
theorem frozen_no_acquisition (f : S → U → S) (m : S → M) (h : Frozen f) : ¬ Acquires f m := by rintro ⟨s,u,hn⟩; apply hn; rw [h s u]
theorem identity_frozen : Frozen (fun (s : S) (_ : U) => s) := by intro s u; rfl
def ProtectedSubsetTarget (f : S → U → S) (old new : S → M) : Prop := (∀ s u, old (f s u) = old s) ∧ Acquires f new

end Knowledge.Counterexamples.PreservationAndPlasticity
