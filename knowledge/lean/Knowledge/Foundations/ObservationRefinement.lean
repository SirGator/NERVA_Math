import Mathlib

/-!
# Information refinement and decision feasibility

Sources / inspiration: MATHLIB, NERVA-COUPLING.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Foundations.ObservationRefinement

def Refines (fine : S → F) (coarse : S → C) : Prop := ∃ g : F → C, ∀ s, g (fine s) = coarse s
def Solves (o : S → O) (target : S → A) : Prop := ∃ g : O → A, ∀ s, g (o s) = target s
theorem refinement_refl (o : S → O) : Refines o o := ⟨id, fun _ => rfl⟩
theorem refinement_trans (a : S → A) (b : S → B) (c : S → C) (h₁ : Refines a b) (h₂ : Refines b c) : Refines a c := by
  obtain ⟨f,hf⟩ := h₁; obtain ⟨g,hg⟩ := h₂; exact ⟨g ∘ f, fun s => by simp [Function.comp_def,hf,hg]⟩
theorem refine_preserves_solution (fine : S → F) (coarse : S → C) (t : S → A) (hr : Refines fine coarse) (hs : Solves coarse t) : Solves fine t := by
  obtain ⟨f,hf⟩ := hr; obtain ⟨g,hg⟩ := hs; exact ⟨g ∘ f, fun s => by simp [Function.comp_def,hf,hg]⟩
theorem pair_refines_left (a : S → A) (b : S → B) : Refines (fun s => (a s,b s)) a := ⟨Prod.fst, fun _ => rfl⟩
theorem pair_refines_right (a : S → A) (b : S → B) : Refines (fun s => (a s,b s)) b := ⟨Prod.snd, fun _ => rfl⟩
def MinimalSufficientTarget (o : S → O) (t : S → A) : Prop := Solves o t ∧ ∀ x y, t x = t y → o x = o y

end Knowledge.Foundations.ObservationRefinement
