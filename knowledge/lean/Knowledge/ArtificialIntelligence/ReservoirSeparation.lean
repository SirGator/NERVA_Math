import Mathlib

/-!
# Liquid-state inspired distinction between state separation and readout

Sources / inspiration: MATHLIB, LIQUID-STATE.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.ArtificialIntelligence.ReservoirSeparation

noncomputable section

def Separates (state : H → S) (target : H → A) : Prop := ∀ a b, target a ≠ target b → state a ≠ state b
def ExactReadout (state : H → S) (target : H → A) (read : S → A) : Prop := ∀ h, read (state h)=target h
theorem readout_requires_separation (state : H → S) (target : H → A) (read : S → A) (h : ExactReadout state target read) : Separates state target := by
  intro a b hn he; apply hn; rw [← h a,← h b,he]
theorem separation_preserved_injective (state : H → S) (target : H → A) (g : S → T) (hg : Function.Injective g) (h : Separates state target) : Separates (g ∘ state) target := by intro a b hn he; exact h a b hn (hg he)
theorem constant_readout_failure (state : H → S) (target : H → A) (a b : H) (hn : target a ≠ target b) (c : A) : ¬ExactReadout state target (fun _ => c) := by intro h; exact hn ((h a).symm.trans (h b))

end

end Knowledge.ArtificialIntelligence.ReservoirSeparation
