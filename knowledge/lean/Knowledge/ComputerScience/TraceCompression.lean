import Mathlib

/-!
# Finite history compression and collision limits

Sources / inspiration: MATHLIB, SHANNON, CAUSALSTATE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.ComputerScience.TraceCompression

variable {H C Y : Type*}
def Lossless (encode : H → C) (decode : C → H) : Prop := Function.LeftInverse decode encode
theorem lossless_injective (encode : H → C) (decode : C → H) (h : Lossless encode decode) : Function.Injective encode := h.injective
theorem no_lossless_smaller [Fintype H] [Fintype C] (encode : H → C) (decode : C → H) (h : Fintype.card C < Fintype.card H) : ¬ Lossless encode decode := by
  intro hl; exact (not_le_of_gt h) (Fintype.card_le_of_injective encode (lossless_injective encode decode hl))
def TaskLossless (encode : H → C) (target : H → Y) : Prop := ∃ read : C → Y, ∀ h, read (encode h) = target h
theorem lossless_task (encode : H → C) (decode : C → H) (target : H → Y) (h : Lossless encode decode) : TaskLossless encode target := ⟨target ∘ decode,fun x => congrArg target (h x)⟩
def OnlineCompressionTarget (encode : List U → C) (step : C → U → C) : Prop := ∀ h u, step (encode h) u = encode (h++[u])

end Knowledge.ComputerScience.TraceCompression
