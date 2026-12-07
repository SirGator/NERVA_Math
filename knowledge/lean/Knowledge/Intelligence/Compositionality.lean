import Mathlib

/-!
# Compositional representations and systematic recombination

Sources / inspiration: CHOLLET, MATHLIB.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Intelligence.Compositionality

def Compositional [Mul X] [Mul Y] (f : X → Y) : Prop := ∀ a b, f (a*b) = f a*f b
def ContextInvariant (f : X → C → Y) : Prop := ∀ x a b, f x a = f x b
def PreservesRelation (f : X → Y) (r : X → X → Prop) (s : Y → Y → Prop) : Prop := ∀ x y, r x y → s (f x) (f y)
def ReflectsRelation (f : X → Y) (r : X → X → Prop) (s : Y → Y → Prop) : Prop := ∀ x y, s (f x) (f y) → r x y

theorem composition_closed [Mul X] [Mul Y] [Mul Z] (f : X → Y) (g : Y → Z) (hf : Compositional f) (hg : Compositional g) : Compositional (g ∘ f) := by intro a b; simp [Function.comp_def,hf,hg]
theorem relation_composition (f : X → Y) (g : Y → Z) (r : X → X → Prop) (s : Y → Y → Prop) (t : Z → Z → Prop) (hf : PreservesRelation f r s) (hg : PreservesRelation g s t) : PreservesRelation (g ∘ f) r t := by intro a b hab; exact hg _ _ (hf a b hab)
theorem reflect_equality_injective (f : X → Y) (h : ReflectsRelation f Eq Eq) : Function.Injective f := by intro x y he; exact h x y he
theorem context_invariance_excludes_switch (f : X → C → Y) (h : ContextInvariant f) : ¬ ∃ x a b, f x a ≠ f x b := by rintro ⟨x,a,b,hn⟩; exact hn (h x a b)
def SystematicRecombinationTarget [Mul X] [Mul Y] (f : X → Y) (seen : Set X) (target : X → Y) : Prop := Compositional f ∧ (∀ x ∈ seen, f x = target x) ∧ (∀ a ∈ seen, ∀ b ∈ seen, f (a*b) = target (a*b))

end Knowledge.Intelligence.Compositionality
