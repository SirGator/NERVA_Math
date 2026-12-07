import Mathlib

/-!
# Unasserted propositions linking learning, structure and access

Sources / inspiration: MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth. These are propositions to refine and test, not results or new axioms.
-/

namespace Knowledge.OpenProblems.IntegratedResearch

def RobustLocalAcquisitionQuestion (update : L → W → W) (observe : H → L) (initial : W) (read : W → Y) (target : H → Y) : Prop := ∀ h, read (update (observe h) initial)=target h
def UnsupervisedAllocationQuestion (run : List U → S) (alloc : S → I → Prop) (historyA historyB : List U) : Prop := (∃ i, alloc (run historyA) i) ∧ (∃ i, alloc (run historyB) i) ∧ ∀ i, ¬ (alloc (run historyA) i ∧ alloc (run historyB) i)
def PersistentPlasticityQuestion (acquire retain : ℕ → Prop) : Prop := ∀ n, acquire n ∧ retain n
def NativeGeneralizationQuestion (represent : X → S) (read : S → Y) (target : X → Y) (heldOut : Set X) : Prop := ∀ x ∈ heldOut, read (represent x)=target x
def StructureBudgetQuestion (edges : ℕ → ℕ) (nativeScore : ℕ → ℝ) (B : ℕ) (δ : ℝ) : Prop := (∀ n, edges n ≤ B) ∧ ∃ n, δ ≤ nativeScore n-nativeScore 0
def RobustCausalRecallQuestion (effect : I → ℝ) (valid : Set I) (δ : ℝ) : Prop := valid.Nonempty ∧ ∀ i ∈ valid, δ ≤ effect i
def ContextualInterferenceQuestion (old newRead : S → ℝ) (step : S → U → S) (s : S) (context : U) (ε δ : ℝ) : Prop := |old (step s context)-old s|≤ε ∧ δ ≤ newRead (step s context)-newRead s
def EmergentSelfModelQuestion (read : S → M) (step : S → U → S) : Prop := ∃ predict : M → U → M, ∀ s u, predict (read s) u=read (step s u)
def AdaptiveIntegrationQuestion (crossA crossB separation : S → ℝ) (s : S) (δ : ℝ) : Prop := δ ≤ crossA s ∧ δ ≤ crossB s ∧ δ ≤ separation s

end Knowledge.OpenProblems.IntegratedResearch
