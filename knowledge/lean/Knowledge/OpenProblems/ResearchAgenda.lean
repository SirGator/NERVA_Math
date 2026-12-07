import Mathlib
import Knowledge.Foundations.Systems
import Knowledge.ArtificialIntelligence.Learning
import Knowledge.Emergence.LocalToGlobal

/-!
# Open research statements (not axioms)

Sources / inspiration: NERVA-FRAME, BENNA, AI-CONSCIOUSNESS, COGITATE.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.OpenProblems.ResearchAgenda

open Knowledge.Foundations.Systems
open Knowledge.ArtificialIntelligence.Learning
open Knowledge.Emergence.LocalToGlobal

/-- Separate open propositions from theorems; no assertion of truth. -/
def PersistentMemoryProblem (states : ℕ → S) (score : S → ℝ) (δ : ℝ) : Prop := 0 < δ ∧ ∀ n, δ ≤ score (states n)

def PlasticityWithoutInterferenceProblem (step : S → X → S) (old new : S → ℝ) (gap ε : ℝ) : Prop :=
  ∃ s x, Acquisition new s (step s x) gap ∧ Retention old s (step s x) ε

def EmergentAssignmentProblem (step : S → X → S) (initial : S) (assign : S → X → I) (a b : X) : Prop :=
  a ≠ b ∧ assign initial a = assign initial b ∧ ∃ xs, assign (runFrom step initial xs) a ≠ assign (runFrom step initial xs) b

def BoundedLifelongLearningProblem (step : S → X → S) (scores : ℕ → S → ℝ) (states : ℕ → S) (gap ε B : ℝ) : Prop :=
  LifelongLearningTarget step scores states gap ε ∧ ∀ n, BoundedScore (scores n) B

def ReplayWithoutExternalLabelsProblem (step : S → S) (memory : S → ℝ) (s : S) (gap : ℝ) : Prop :=
  0 < gap ∧ ∃ n, memory s + gap ≤ memory ((step^[n]) s)

def CausalMechanismNecessityProblem (enabled disabled : S → X → S) (score : S → ℝ) (s : S) (xs : List X) (gap : ℝ) : Prop :=
  0 < gap ∧ score (runFrom disabled s xs)+gap ≤ score (runFrom enabled s xs)

def RobustGeneralizationProblem (predict : S → X → Y) (target : X → Y) (s : S) (test : Set X) (perturb : X → X → Prop) : Prop :=
  ∀ x ∈ test, ∀ y, perturb x y → predict s y = target x

def CrossScaleConsistencyProblem (micro : S → X → S) («macro» : T → X → T) (abstract : S → T) : Prop :=
  ∀ s x, abstract (micro s x) = «macro» (abstract s) x

def JointMemoryAndIntegrationProblem (memory integration : S → ℝ) (states : ℕ → S) (m i : ℝ) : Prop :=
  ∀ n, m ≤ memory (states n) ∧ i ≤ integration (states n)

def ConsciousnessIndicatorValidityProblem (indicator : S → Prop) (independentCriterion : S → Prop) : Prop :=
  ∀ s, indicator s ↔ independentCriterion s

end Knowledge.OpenProblems.ResearchAgenda
