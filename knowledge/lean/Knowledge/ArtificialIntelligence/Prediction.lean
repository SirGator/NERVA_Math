import Mathlib

/-!
# Prediction, environmental uncertainty and internal residuals

Sources / inspiration: NERVA-FRAME, CHOLLET, MATHLIB.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.ArtificialIntelligence.Prediction

def Predictor (X : Type*) := List X → X

def Predicts (f : Predictor X) (history : List X) (next : X) : Prop := f history = next

def DeterministicEnvironment (next : List X → X → Prop) : Prop := ∀ h a b, next h a → next h b → a = b

def PerfectPredictor (f : Predictor X) (next : List X → X → Prop) : Prop := ∀ h x, next h x → Predicts f h x

theorem perfect_predictor_requires_unique_next (f : Predictor X) (next : List X → X → Prop) (h : PerfectPredictor f next) :
    DeterministicEnvironment next := by
  intro xs a b ha hb; exact (h xs a ha).symm.trans (h xs b hb)

def BoundedPrediction (f : List ℝ → ℝ) (B : ℝ) : Prop := ∀ h, |f h| ≤ B

def Accurate (f : List ℝ → ℝ) (next : List ℝ → ℝ) (ε : ℝ) : Prop := ∀ h, |f h - next h| ≤ ε

theorem bounded_prediction_limits_environment (f next : List ℝ → ℝ) (B ε : ℝ)
    (h₁ : BoundedPrediction f B) (h₂ : Accurate f next ε) (xs : List ℝ) : |next xs| ≤ B+ε := by
  have ha := abs_le.mp (h₁ xs); have hb := abs_le.mp (h₂ xs)
  apply abs_le.mpr; constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

def residual (prediction observation : ℝ) : ℝ := observation-prediction

def update (α prediction observation : ℝ) : ℝ := prediction+α*residual prediction observation

theorem residual_after_update (α p y : ℝ) : residual (update α p y) y = (1-α)*residual p y := by unfold residual update; ring

theorem perfect_prediction_no_residual (x : ℝ) : residual x x = 0 := by simp [residual]

def InternalError (state : S) (predict measure : S → ℝ) : ℝ := measure state - predict state

def PredictionImprovementTarget (score : S → ℝ) (step : S → X → S) (s : S) (x : X) : Prop := score (step s x) < score s

end Knowledge.ArtificialIntelligence.Prediction
