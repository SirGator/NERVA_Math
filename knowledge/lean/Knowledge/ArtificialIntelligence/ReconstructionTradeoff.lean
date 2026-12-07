import Mathlib

/-!
# Distinguish relevant feature recovery from full reconstruction

Sources / inspiration: MATHLIB, BOTTLENECK-ORIGINAL.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.ArtificialIntelligence.ReconstructionTradeoff

noncomputable section

def Recovers (code : X → C) (feature : X → Y) : Prop := ∃ read : C → Y, ∀ x,read (code x)=feature x
theorem recovery_composes (code : X → C) (feature : X → Y) (g : Y → Z) (h : Recovers code feature) : Recovers code (g ∘ feature) := by
  obtain ⟨d,hd⟩ := h; exact ⟨g ∘ d,fun x => congrArg g (hd x)⟩
theorem full_recovery_implies_feature (code : X → C) (feature : X → Y) (h : Recovers code (id : X → X)) : Recovers code feature := by exact recovery_composes code id feature h
theorem feature_collision_bound (code : X → C) (feature : X → ℝ) (read : C → ℝ) (a b : X) (h : code a=code b) : |feature a-feature b| ≤ |feature a-read (code a)|+|feature b-read (code b)| := by
  rw [← h,← abs_sub_comm (feature b)]
  calc
   |feature a-feature b| = |(feature a-read (code a))+(read (code a)-feature b)| := by ring_nf
   _ ≤ _ := abs_add_le _ _

end

end Knowledge.ArtificialIntelligence.ReconstructionTradeoff
