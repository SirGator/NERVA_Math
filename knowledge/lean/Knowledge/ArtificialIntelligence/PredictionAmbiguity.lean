import Mathlib

/-!
# Hidden future classes and irreversible representation aliasing

Sources / inspiration: MATHLIB, PREDINFO, CAUSALSTATE.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.PredictionAmbiguity

variable {H R F : Type*}
def PredictivelySufficient (encode : H → R) (future : H → F) : Prop := ∃ decode : R → F, ∀ h, decode (encode h)=future h
theorem collision_impossible (encode : H → R) (future : H → F) {a b : H} (he : encode a=encode b) (hf : future a ≠ future b) : ¬ PredictivelySufficient encode future := by rintro ⟨d,hd⟩; apply hf; rw [← hd a,← hd b,he]
theorem refinement_preserves_sufficiency {Q : Type*} (e : H → R) (g : Q → R) (e' : H → Q) (f : H → F) (h : ∀ x, g (e' x)=e x) (hs : PredictivelySufficient e f) : PredictivelySufficient e' f := by obtain ⟨d,hd⟩ := hs; exact ⟨d ∘ g,by intro x; change d (g (e' x))=f x; rw [h,hd]⟩
theorem injective_encoding_sufficient [Nonempty F] (e : H → R) (f : H → F) (h : Function.Injective e) : PredictivelySufficient e f := by classical; use fun r => if hr : ∃ x, e x=r then f (Classical.choose hr) else Classical.choice inferInstance; intro x; have hx : ∃ y, e y=e x := ⟨x,rfl⟩; rw [dif_pos hx]; congr 1; exact h (Classical.choose_spec hx)
def MinimalPredictiveEncodingTarget (e : H → R) (f : H → F) : Prop := ∀ a b, e a=e b ↔ f a=f b

end Knowledge.ArtificialIntelligence.PredictionAmbiguity
