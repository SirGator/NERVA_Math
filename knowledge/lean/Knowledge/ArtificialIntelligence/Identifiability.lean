import Mathlib

/-!
# Observational ambiguity, competing predictors and discriminating data

Sources / inspiration: MATHLIB, CHOLLET, NERVA-FRAME.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ArtificialIntelligence.Identifiability

def Fits (f : X → Y) (data : List (X × Y)) : Prop := ∀ p ∈ data, f p.1=p.2
def AgreeOn (f g : X → Y) (D : Set X) : Prop := ∀ x ∈ D, f x=g x
def Identified (H : Set (X → Y)) (data : List (X × Y)) : Prop := ∀ f ∈ H, ∀ g ∈ H, Fits f data → Fits g data → f=g
theorem fits_empty (f : X → Y) : Fits f [] := by simp [Fits]
theorem fits_cons (f : X → Y) (p : X × Y) (data : List (X × Y)) : Fits f (p::data) ↔ f p.1=p.2 ∧ Fits f data := by simp [Fits]
theorem conflicting_labels (f : X → Y) (x : X) (a b : Y) (h : a ≠ b) : ¬ Fits f [(x,a),(x,b)] := by intro hf; exact h ((hf (x,a) (by simp)).symm.trans (hf (x,b) (by simp)))
theorem ambiguity_blocks_identification (H : Set (X → Y)) (d : List (X × Y)) (f g : X → Y) (hf : f ∈ H) (hg : g ∈ H) (ha : Fits f d) (hb : Fits g d) (hn : f ≠ g) : ¬ Identified H d := by intro h; exact hn (h f hf g hg ha hb)
def DiscriminatingExperiment (f g : X → Y) (x : X) : Prop := f x ≠ g x
def UnsupervisedIdentifiabilityTarget (observe : M → D) (target : M → Y) : Prop := ∀ a b, observe a=observe b → target a=target b

end Knowledge.ArtificialIntelligence.Identifiability
