import Mathlib

/-!
# Pairwise objectives and collapse without separation

Sources / inspiration: MATHLIB, CHOLLET, INFOMORPHIC.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ArtificialIntelligence.ContrastiveStructure

def PairAgreement (r : X → Z) (positive : X → X → Prop) : Prop := ∀ a b, positive a b → r a=r b
def PairSeparation (r : X → Z) (negative : X → X → Prop) : Prop := ∀ a b, negative a b → r a ≠ r b
def Collapsed (r : X → Z) : Prop := ∀ a b, r a=r b
def SquaredAlignment (a b : ℝ) : ℝ := (a-b)^2
theorem constant_alignment (z : Z) (positive : X → X → Prop) : PairAgreement (fun _ : X => z) positive := by intro a b h; rfl
theorem collapse_fails_negative (r : X → Z) (negative : X → X → Prop) (h : Collapsed r) (a b : X) (hn : negative a b) : ¬ PairSeparation r negative := by intro hs; exact hs a b hn (h a b)
theorem inconsistent_pairs (r : X → Z) (pos neg : X → X → Prop) (a b : X) (hp : pos a b) (hn : neg a b) : ¬ (PairAgreement r pos ∧ PairSeparation r neg) := by rintro ⟨h,k⟩; exact k a b hn (h a b hp)
theorem alignment_nonneg (a b : ℝ) : 0 ≤ SquaredAlignment a b := sq_nonneg _
def EndogenousPairSelectionTarget (history : S → List X) (positive negative : X → X → Prop) : Prop := ∃ choose : List X → X → X → Bool, ∀ s a b, (positive a b → choose (history s) a b=true) ∧ (negative a b → choose (history s) a b=false)

end Knowledge.ArtificialIntelligence.ContrastiveStructure
