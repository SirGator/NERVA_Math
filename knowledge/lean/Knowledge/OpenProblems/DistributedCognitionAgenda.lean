import Mathlib

/-!
# Open targets for combining distributed memory, adaptation and access

Sources / inspiration: MATHLIB, NERVA-FRAME, MIXED-SELECTIVITY, SYNAPTIC-WM.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.OpenProblems.DistributedCognitionAgenda

noncomputable section

def RobustDistributedMemoryProblem (encode : C → S) (perturb : P → S → S) (read : S → C) : Prop := ∀ c p, read (perturb p (encode c))=c
def EmergentContextRoutingProblem (learn : List U → S) (read : S → C → X → Y) (target : List U → C → X → Y) : Prop := ∀ h c x, read (learn h) c x=target h c x
def LatentSelectiveRecallProblem (encode : C → S) (cue : C → U) (read : S → U → ℝ) (margin : ℝ) : Prop := 0<margin ∧ ∀ a b, a≠b → margin ≤ read (encode a) (cue a)-read (encode a) (cue b)
def PlasticTurnoverProblem (advance : S → U → S) (read : S → C → ℝ) (preserve : S → U → C → Prop) : Prop := ∀ s u c, preserve s u c → read (advance s u) c=read s c
def JointLocalPredictiveAccessProblem (observe : S → O) (predict : S → Y) (access : S → A) : Prop := ∃ f : O → Y × A, ∀ s, f (observe s)=(predict s,access s)

end

end Knowledge.OpenProblems.DistributedCognitionAgenda
