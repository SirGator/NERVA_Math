import Mathlib
import Knowledge.Foundations.Locality

/-!
# Open targets: memory, local plasticity, causal access and resources

Sources / inspiration: MATHLIB, NERVA-FRAME, NERVA-COUPLING.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.OpenProblems.IntegratedAdaptiveCausalAgenda

noncomputable section

open Knowledge.Foundations.Locality
def RobustLocalUpdateTarget (observe : S → L) (desired : S → ℝ) (ε : ℝ) : Prop := ∃ update : L → ℝ, ∀ s, |update (observe s)-desired s|≤ε
def ContinualResourceTarget (resource : ℕ → ℝ) (plasticity : ℕ → ℝ) (ε : ℝ) : Prop := ∀ n, 0≤resource n ∧ ε≤plasticity n
def NativeMemoryAfterInterventionTarget (recall : S → Y) (perturb : S → S) (memory : S → Y) : Prop := ∀ s, recall (perturb s)=memory s
def EndogenousSelectiveModulationTarget (e m desired : S → ℝ) : Prop := ∀ s,e s*m s=desired s
def MechanismIdentificationTarget (experiment : E → M → Y) : Prop := ∀ a b, a≠b→∃ e,experiment e a≠experiment e b
def CrossTimescaleIndependenceHypothesis (fast slow : S → S) : Prop := ∀ s, fast (slow s)=slow (fast s)

end

end Knowledge.OpenProblems.IntegratedAdaptiveCausalAgenda
