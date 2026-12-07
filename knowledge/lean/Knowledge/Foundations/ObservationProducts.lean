import Mathlib
import Knowledge.Foundations.Locality

/-!
# Joint observation and strict information refinement

Sources / inspiration: MATHLIB, NERVA-COUPLING.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Foundations.ObservationProducts

noncomputable section

open Knowledge.Foundations.Locality
def Joint (f : S → A) (g : S → B) : S → A × B := fun s => (f s,g s)
theorem joint_preserves_left (f : S → A) (g : S → B) (d : S → Y) (h : FactorsThrough f d) : FactorsThrough (Joint f g) d := by
  obtain ⟨k,hk⟩ := h; exact ⟨fun p => k p.1,hk⟩
theorem joint_preserves_right (f : S → A) (g : S → B) (d : S → Y) (h : FactorsThrough g d) : FactorsThrough (Joint f g) d := by
  obtain ⟨k,hk⟩ := h; exact ⟨fun p => k p.2,hk⟩
theorem joint_factor_pair (f : S → A) (g : S → B) (d : S → Y) (e : S → Z) (hd : FactorsThrough f d) (he : FactorsThrough g e) : FactorsThrough (Joint f g) (Joint d e) := by
  obtain ⟨k,hk⟩ := hd; obtain ⟨l,hl⟩ := he
  refine ⟨fun p => (k p.1,l p.2),?_⟩; intro s; simp [Joint,hk s,hl s]
theorem joint_collision (f : S → A) (g : S → B) (x y : S) (hf : f x = f y) (hg : g x = g y) : Joint f g x = Joint f g y := by simp [Joint,hf,hg]

end

end Knowledge.Foundations.ObservationProducts
