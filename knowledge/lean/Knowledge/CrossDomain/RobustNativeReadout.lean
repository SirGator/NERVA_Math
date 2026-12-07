import Knowledge.Mathematics.RobustMargins

/-!
# Robust native recall and latent memory

Sources / inspiration: MATHLIB, NERVA-DEFERRED, HOPFIELD.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.CrossDomain.RobustNativeReadout

open Knowledge.Mathematics.RobustMargins
def NativeSelectivity (target distractor margin : ℝ) : Prop := margin ≤ target-distractor
theorem robust_native (a b a' b' δ ε : ℝ) (h : NativeSelectivity a b δ) (ha : Perturbation a a' ε) (hb : Perturbation b b' ε) (hd : 2*ε < δ) : b' < a' := robust_order a b a' b' δ ε h ha hb hd
theorem silent_target_cannot_select (b δ : ℝ) (hb : 0 ≤ b) (hd : 0 < δ) : ¬ NativeSelectivity 0 b δ := by unfold NativeSelectivity; linarith
theorem gain_not_enough (a b k : ℝ) (h : a = b) : k*a-k*b = 0 := by rw [h]; ring
def NativeRecallUnderInterferenceTarget (a b δ ε : ℝ) : Prop := NativeSelectivity a b δ ∧ 2*ε < δ

end Knowledge.CrossDomain.RobustNativeReadout
