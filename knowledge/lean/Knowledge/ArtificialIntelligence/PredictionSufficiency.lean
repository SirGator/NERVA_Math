import Mathlib
import Knowledge.Foundations.Locality

/-!
# Future-relevant compression as conditional factorization

Sources / inspiration: MATHLIB, BOTTLENECK-ORIGINAL.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.ArtificialIntelligence.PredictionSufficiency

noncomputable section

open Knowledge.Foundations.Locality
def PredictivelySufficient (c : H → C) (future : H → F) : Prop := FactorsThrough c future
theorem downstream_prediction (c : H → C) (f : H → F) (g : F → Y) (h : PredictivelySufficient c f) : PredictivelySufficient c (g ∘ f) := by
  obtain ⟨k,hk⟩ := h; exact ⟨g ∘ k,fun x => congrArg g (hk x)⟩
theorem insufficient_collision (c : H → C) (f : H → F) (a b : H) (hc : c a=c b) (hf : f a≠f b) : ¬ PredictivelySufficient c f := impossible_local_target c f a b hc hf
theorem deterministic_refinement (c : H → C) (d : C → D) (f : H → F) (h : PredictivelySufficient (d ∘ c) f) : PredictivelySufficient c f := by
  obtain ⟨k,hk⟩ := h; exact ⟨k ∘ d,hk⟩

end

end Knowledge.ArtificialIntelligence.PredictionSufficiency
