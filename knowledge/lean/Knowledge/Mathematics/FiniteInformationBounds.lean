import Mathlib

/-!
# Finite coding, collision and compression limits

Sources / inspiration: MATHLIB, SHANNON, BOTTLENECK.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.FiniteInformationBounds

def Lossless (enc : X → C) (dec : C → X) : Prop := ∀ x, dec (enc x) = x
def FiberConstant (enc : X → C) (target : X → Y) : Prop := ∀ x y, enc x = enc y → target x = target y
def LosslessFor (enc : X → C) (dec : C → Y) (target : X → Y) : Prop := ∀ x, dec (enc x) = target x
theorem lossless_injective (enc : X → C) (dec : C → X) (h : Lossless enc dec) : Function.Injective enc := by intro x y he; rw [← h x, ← h y, he]
theorem lossless_card [Fintype X] [Fintype C] (enc : X → C) (dec : C → X) (h : Lossless enc dec) : Fintype.card X ≤ Fintype.card C := Fintype.card_le_of_injective enc (lossless_injective enc dec h)
theorem insufficient_capacity [Fintype X] [Fintype C] (enc : X → C) (dec : C → X) (h : Fintype.card C < Fintype.card X) : ¬ Lossless enc dec := by intro hl; exact (not_le_of_gt h) (lossless_card enc dec hl)
theorem task_sufficient_fiber (enc : X → C) (dec : C → Y) (target : X → Y) (h : LosslessFor enc dec target) : FiberConstant enc target := by intro x y he; rw [← h x, ← h y, he]
theorem compression_composes (e : X → C) (f : C → D) (g : D → C) (d : C → X) (h : Lossless e d) (k : Lossless f g) : Lossless (f ∘ e) (d ∘ g) := by intro x; simp only [Function.comp_apply]; rw [k, h]
def TaskPreservingCompressionTarget [Fintype X] [Fintype C] (target : X → Y) : Prop := Fintype.card C < Fintype.card X ∧ ∃ (e : X → C) (d : C → Y), LosslessFor e d target

end Knowledge.Mathematics.FiniteInformationBounds
