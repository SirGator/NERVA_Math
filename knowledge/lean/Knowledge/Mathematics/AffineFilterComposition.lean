import Mathlib

/-!
# Composition and noncommutation of affine filters

Sources / inspiration: MATHLIB, FADING.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Mathematics.AffineFilterComposition

noncomputable section

def filt (a b x : ℝ) := a*x+b
theorem compose (a b c d x : ℝ) : filt c d (filt a b x)=filt (c*a) (c*b+d) x := by unfold filt; ring
theorem order_difference (a b c d x : ℝ) : filt c d (filt a b x)-filt a b (filt c d x)=(c-1)*b-(a-1)*d := by unfold filt; ring
theorem commute_iff (a b c d : ℝ) : (∀ x, filt c d (filt a b x)=filt a b (filt c d x)) ↔ (c-1)*b=(a-1)*d := by
  constructor
  · intro h; have hd := order_difference a b c d 0; rw [h 0,sub_self] at hd; linarith
  · intro h x; have hd := order_difference a b c d x; linarith

end

end Knowledge.Mathematics.AffineFilterComposition
