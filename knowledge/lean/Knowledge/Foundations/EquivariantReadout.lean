import Mathlib

/-!
# Equivariance of local dynamics and invariant observations

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Foundations.EquivariantReadout

noncomputable section

def Equivariant (f : S → T) (g : S → S) (h : T → T) : Prop := ∀ x, f (g x)=h (f x)
def InvariantReadout (f : S → T) (g : S → S) : Prop := ∀ x, f (g x)=f x
theorem composition_equivariant (f : S → T) (k : T → U) (g : S → S) (h : T → T) (j : U → U) (hf : Equivariant f g h) (hk : Equivariant k h j) : Equivariant (k ∘ f) g j := by
  intro x; simp only [Function.comp_apply]; rw [hf x,hk (f x)]
theorem invariant_after_equivariance (f : S → T) (k : T → U) (g : S → S) (h : T → T) (hf : Equivariant f g h) (hk : InvariantReadout k h) : InvariantReadout (k ∘ f) g := by
  intro x; simp only [Function.comp_apply]; rw [hf x,hk (f x)]
theorem invariant_readout_loses_orbit (f : S → T) (g : S → S) (h : InvariantReadout f g) (x : S) (hne : g x ≠ x) : ¬ Function.Injective f := by
  intro hi; exact hne (hi (h x))

end

end Knowledge.Foundations.EquivariantReadout
