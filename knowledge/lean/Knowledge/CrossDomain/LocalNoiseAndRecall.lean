import Mathlib
import Knowledge.Mathematics.FiniteChannelErrors
import Knowledge.Neurobiology.AxonalReliability

/-!
# Bridge from binary transmission reliability to native discrimination

Sources / inspiration: MATHLIB, SHANNON, NERVA-DEFERRED.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.LocalNoiseAndRecall

open Knowledge.Mathematics.FiniteChannelErrors
open Knowledge.Neurobiology.AxonalReliability
def NativeBinaryRecall (p δ : ℝ) : Prop := 0<δ ∧ δ≤reliability p
theorem fair_middle_blocks_recall (p r δ : ℝ) : ¬ NativeBinaryRecall (pathError p (1/2) r) δ := by rw [fair_middle_erases]; unfold NativeBinaryRecall reliability; norm_num; intro h; linarith [h.1,h.2]
theorem path_recall_requires_product (p q r δ : ℝ) (h : NativeBinaryRecall (pathError p q r) δ) : δ≤reliability p*reliability q*reliability r := by rw [← path_reliability]; exact h.2
theorem perfect_path_passes (δ : ℝ) (h₁ : 0<δ) (h₂ : δ≤1) : NativeBinaryRecall (pathError 0 0 0) δ := by rw [no_noise_chain]; exact ⟨h₁,by simpa [reliability] using h₂⟩
def EffectivePathDiagnosticTarget (native forced δ : ℝ) : Prop := ¬ NativeBinaryRecall native δ ∧ NativeBinaryRecall forced δ

end Knowledge.CrossDomain.LocalNoiseAndRecall
