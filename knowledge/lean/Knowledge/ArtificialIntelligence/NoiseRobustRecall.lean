import Mathlib

/-!
# Error-correcting association and ambiguity

Sources / inspiration: MATHLIB, HOPFIELD.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.ArtificialIntelligence.NoiseRobustRecall

variable {X C : Type*}
def Corrects (encode : C → X) (decode : X → C) (noise : X → X → Prop) : Prop := ∀ c x, noise (encode c) x → decode x = c
def DisjointNoise (encode : C → X) (noise : X → X → Prop) : Prop := ∀ a b x, noise (encode a) x → noise (encode b) x → a = b
theorem correction_implies_disjoint (encode : C → X) (decode : X → C) (noise : X → X → Prop) (h : Corrects encode decode noise) : DisjointNoise encode noise := fun a b x ha hb => (h a x ha).symm.trans (h b x hb)
theorem ambiguous_recall_impossible (encode : C → X) (noise : X → X → Prop) (a b : C) (x : X) (hd : a ≠ b) (ha : noise (encode a) x) (hb : noise (encode b) x) : ¬ ∃ decode, Corrects encode decode noise := by rintro ⟨d,h⟩; exact hd (correction_implies_disjoint encode d noise h a b x ha hb)
theorem exact_recall (encode : C → X) (decode : X → C) (noise : X → X → Prop) (h : Corrects encode decode noise) (hr : ∀ x, noise x x) : Function.LeftInverse decode encode := fun c => h c (encode c) (hr _)
def EmergentCorrectionTarget (encode : C → X) (noise : X → X → Prop) : Prop := ∃ decode, Corrects encode decode noise

end Knowledge.ArtificialIntelligence.NoiseRobustRecall
