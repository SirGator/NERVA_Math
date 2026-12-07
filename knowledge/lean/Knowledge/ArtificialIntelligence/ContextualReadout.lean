import Mathlib

/-!
# Context-dependent feature selection and readout collisions

Sources / inspiration: MATHLIB, MIXED-SELECTIVITY.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.ContextualReadout

noncomputable section

def readout (g : Bool) (x y : ℝ) : ℝ := if g then x else y
theorem select_left (x y : ℝ) : readout true x y=x := rfl
theorem select_right (x y : ℝ) : readout false x y=y := rfl
theorem context_needed (x y : ℝ) (h : x≠y) : ¬ ∃ f : ℝ × ℝ → ℝ, ∀ g, f (x,y)=readout g x y := by
  rintro ⟨f,hf⟩; apply h; exact (hf true).symm.trans (hf false)
def ContextTransferTarget (encode : C → X → S) (decode : S → Y) (target : C → X → Y) : Prop := ∀ c x, decode (encode c x)=target c x

end

end Knowledge.ArtificialIntelligence.ContextualReadout
