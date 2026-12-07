import Mathlib

/-!
# Behavioral equivalence and sufficient state

Sources / inspiration: MATHLIB, CAUSALSTATE, NERVA-FRAME.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Foundations.BehavioralEquivalence

variable {S U Y R : Type*}
def Behavior (f : S → List U → Y) (a b : S) : Prop := ∀ h, f a h = f b h
def Sufficient (encode : S → R) (f : S → List U → Y) : Prop := ∀ a b, encode a = encode b → Behavior f a b
def ExactRepresentation (encode : S → R) (f : S → List U → Y) : Prop := ∀ a b, encode a = encode b ↔ Behavior f a b
theorem behavior_refl (f : S → List U → Y) (a : S) : Behavior f a a := fun _ => rfl
theorem behavior_symm (f : S → List U → Y) {a b : S} (h : Behavior f a b) : Behavior f b a := fun l => (h l).symm
theorem behavior_trans (f : S → List U → Y) {a b c : S} (h : Behavior f a b) (k : Behavior f b c) : Behavior f a c := fun l => (h l).trans (k l)
theorem exact_sufficient (e : S → R) (f : S → List U → Y) (h : ExactRepresentation e f) : Sufficient e f := fun a b hab => (h a b).mp hab
theorem insufficient_of_future_difference (e : S → R) (f : S → List U → Y) (a b : S) (l : List U) (he : e a = e b) (hf : f a l ≠ f b l) : ¬ Sufficient e f := fun h => hf (h a b he l)
def MinimalPredictiveStateTarget (e : S → R) (f : S → List U → Y) : Prop := ExactRepresentation e f

end Knowledge.Foundations.BehavioralEquivalence
