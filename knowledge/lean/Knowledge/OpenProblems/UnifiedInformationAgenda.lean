import Mathlib

/-!
# Formal open goals for endogenous causal learning, not axioms

Sources / inspiration: MATHLIB, NERVA-FRAME, NERVA-COUPLING, PREDINFO, SYNAPTIC-SAMPLING.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.OpenProblems.UnifiedInformationAgenda

variable {S U Y H R I : Type*}
def EndogenousContextConstructionProblem (step : S → U → S) (localObs : S → R) (desired : S → Y) : Prop := ∃ read : R → Y, ∀ s u, read (localObs (step s u))=desired (step s u)
def SelectiveConservationProblem (step : S → U → S) (memory : S → ℝ) («protected» : U → Prop) : Prop := ∀ s u, «protected» u → memory (step s u)=memory s
def RobustLocalLearningProblem (update : R → ℝ) (target : S → ℝ) (observe : S → R) (ε : ℝ) : Prop := ∀ s, |update (observe s)-target s|≤ε
def EmergentAllocationProblem (repr : H → I → ℝ) (a b : H) (δ : ℝ) : Prop := ∃ i j, i≠j ∧ repr a i≥repr b i+δ ∧ repr b j≥repr a j+δ
def PredictiveMemoryTradeoffProblem (encoder : H → R) (past : H → Y) (future : H → U) : Prop := (∃ dp : R → Y, ∀ h, dp (encoder h)=past h) ∧ (∃ df : R → U, ∀ h, df (encoder h)=future h)
def InternalProxyDiscriminationProblem (proxy : S → ℝ) (property : S → Prop) : Prop := ∃ θ : ℝ, ∀ s, θ≤proxy s ↔ property s

end Knowledge.OpenProblems.UnifiedInformationAgenda
