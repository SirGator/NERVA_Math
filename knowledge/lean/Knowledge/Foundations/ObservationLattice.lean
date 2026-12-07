import Mathlib

/-!
# Ordering observations by information refinement

Sources / inspiration: MATHLIB, NERVA-COUPLING.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Foundations.ObservationLattice

noncomputable section

def Refines (f : S → A) (g : S → B) : Prop := ∀ x y, f x = f y → g x = g y
theorem refinement_refl (f : S → A) : Refines f f := by intro x y h; exact h
theorem refinement_trans (f : S → A) (g : S → B) (h : S → C) (hfg : Refines f g) (hgh : Refines g h) : Refines f h := by intro x y he; exact hgh x y (hfg x y he)
theorem pair_refines_left (f : S → A) (g : S → B) : Refines (fun x => (f x,g x)) f := by intro x y h; exact congrArg Prod.fst h
theorem pair_least_refinement (f : S → A) (g : S → B) (h : S → C) (hf : Refines h f) (hg : Refines h g) : Refines h (fun x => (f x,g x)) := by intro x y he; exact Prod.ext (hf x y he) (hg x y he)

end

end Knowledge.Foundations.ObservationLattice
