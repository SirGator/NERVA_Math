import Mathlib

/-!
# Counterfactual dependence across a bipartition

Sources / inspiration: MATHLIB, IIT, CAUSALMACRO.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth. This is a simple dependence criterion, not IIT 4.0 intrinsic information or Φ.
-/

namespace Knowledge.Consciousness.IntegrationAcrossCuts

def LeftIndependent (f : A × B → A × B) : Prop := ∀ a b c, (f (a,b)).1=(f (a,c)).1
def RightIndependent (f : A × B → A × B) : Prop := ∀ a b c, (f (a,b)).2=(f (c,b)).2
def Separable (f : A × B → A × B) : Prop := ∃ (l : A → A) (r : B → B), ∀ a b, f (a,b)=(l a,r b)
def CrossEffect (f : A × B → A × B) : Prop := (∃ a b c, (f (a,b)).1≠(f (a,c)).1) ∨ (∃ a b c, (f (a,b)).2≠(f (c,b)).2)
theorem separable_left (f : A × B → A × B) (h : Separable f) : LeftIndependent f := by obtain ⟨l,r,h⟩:=h; intro a b c; rw [h,h]
theorem separable_right (f : A × B → A × B) (h : Separable f) : RightIndependent f := by obtain ⟨l,r,h⟩:=h; intro a b c; rw [h,h]
theorem independent_separable (f : A × B → A × B) (a₀ : A) (b₀ : B) (hl : LeftIndependent f) (hr : RightIndependent f) : Separable f := by refine ⟨fun a=>(f (a,b₀)).1,fun b=>(f (a₀,b)).2,?_⟩; intro a b; apply Prod.ext; · exact hl a b b₀; · exact hr a b a₀
theorem cross_effect_nonseparable (f : A × B → A × B) (h : CrossEffect f) : ¬ Separable f := by intro hs; rcases h with ⟨a,b,c,h⟩|⟨a,b,c,h⟩; · exact h (separable_left f hs a b c); · exact h (separable_right f hs a b c)
def BidirectionalIntegrationTarget (f : A × B → A × B) : Prop := (∃ a b c, (f (a,b)).1≠(f (a,c)).1) ∧ (∃ a b c, (f (a,b)).2≠(f (c,b)).2)

end Knowledge.Consciousness.IntegrationAcrossCuts
