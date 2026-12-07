import Mathlib

/-!
# Open goals for emergent learning, diagnosis and capacity

Sources / inspiration: MATHLIB, NERVA-FRAME, ANGLUIN.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.OpenProblems.IdentificationAndDevelopment

noncomputable section

def JointNativeRecallTarget (learn : S → List U → S) (initial : S) (read : S → U → O) (a b : U) (ra rb : O) : Prop := ∃ h : List U, read (learn initial h) a=ra ∧ read (learn initial h) b=rb
def RobustRetentionTarget (step : S → S) (read : S → O) (s : S) (horizon : ℕ) : Prop := ∀ n≤horizon, read ((step^[n]) s)=read s
def EmergentAssignmentTarget (develop : S → List U → S) (assign : S → U → I) (initial : S) (a b : U) : Prop := ∃ history, assign (develop initial history) a≠assign (develop initial history) b
def NoninterferenceTarget (learn : S → U → S) (read : S → U → O) (s : S) (a b : U) : Prop := a≠b → read (learn s b) a=read s a
def DiagnosticSeparabilityTarget (observations : H → I → O) (budgeted : Set I) : Prop := ∀ a b, a≠b → ∃ i∈budgeted, observations a i≠observations b i

end

end Knowledge.OpenProblems.IdentificationAndDevelopment
