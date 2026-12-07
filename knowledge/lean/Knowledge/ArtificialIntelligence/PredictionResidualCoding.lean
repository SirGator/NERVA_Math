import Mathlib

/-!
# Residual coding with exact prediction-plus-error reconstruction

Sources / inspiration: MATHLIB, PREDINFO.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.PredictionResidualCoding

noncomputable section

def residual (prediction observation : ℝ) := observation-prediction
def reconstruct (prediction error : ℝ) := prediction+error
theorem exact_reconstruction (p x : ℝ) : reconstruct p (residual p x)=x := by unfold reconstruct residual; ring
theorem residual_collision (p q x y : ℝ) (h : x-p=y-q) : residual p x=residual q y := h
theorem shifted_baseline (p x c : ℝ) : residual (p+c) (x+c)=residual p x := by unfold residual; ring
theorem residual_alone_noninjective : ¬ Function.Injective (fun z : ℝ × ℝ => residual z.1 z.2) := by
  intro h; have he : (0,0 : ℝ × ℝ)=(1,1) := h (by norm_num [residual]); norm_num at he

end

end Knowledge.ArtificialIntelligence.PredictionResidualCoding
