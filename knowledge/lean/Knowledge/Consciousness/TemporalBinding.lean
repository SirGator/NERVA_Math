import Mathlib

/-!
# Operational binding of jointly represented contents

Sources / inspiration: MATHLIB, GNWT, RPT, TIME-CELLS.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Consciousness.TemporalBinding

def Available (access : C → T → Prop) (x : C) : Prop := ∃ t, access x t
def Joint (access : C → T → Prop) (x y : C) : Prop := ∃ t, access x t ∧ access y t
theorem joint_individual (a : C → T → Prop) (x y : C) (h : Joint a x y) : Available a x ∧ Available a y := by obtain ⟨t,hx,hy⟩ := h; exact ⟨⟨t,hx⟩,⟨t,hy⟩⟩
theorem joint_symm (a : C → T → Prop) (x y : C) (h : Joint a x y) : Joint a y x := by obtain ⟨t,hx,hy⟩ := h; exact ⟨t,hy,hx⟩
theorem separate_not_joint : Available (fun c t : Bool => c = t) true ∧ Available (fun c t : Bool => c = t) false ∧ ¬ Joint (fun c t : Bool => c = t) true false := by
  refine ⟨⟨true,rfl⟩,⟨false,rfl⟩,?_⟩; rintro ⟨t,h₁,h₂⟩; cases t <;> simp_all
def BindingTarget (access : C → T → Prop) (related : C → C → Prop) : Prop := ∀ x y, related x y → Joint access x y

end Knowledge.Consciousness.TemporalBinding
