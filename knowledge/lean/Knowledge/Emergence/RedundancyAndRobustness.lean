import Mathlib

/-!
# Functional degeneracy and single-component failure tolerance

Sources / inspiration: MATHLIB, DEGENERACY.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Emergence.RedundancyAndRobustness

def Replicated (r : I → X → Y) (target : X → Y) : Prop := ∀ i x, r i x=target x
def Survives (alive : Set I) (r : I → X → Y) (target : X → Y) : Prop := ∃ i ∈ alive, ∀ x, r i x=target x
def NecessaryComponent (r : Set I → X → Y) (all : Set I) (i : I) : Prop := ∃ x, r all x≠r (all\{i}) x
theorem replication_survives (r : I → X → Y) (t : X → Y) (alive : Set I) (h : Replicated r t) (ha : alive.Nonempty) : Survives alive r t := by obtain ⟨i,hi⟩:=ha; exact ⟨i,hi,h i⟩
theorem survival_monotone (r : I → X → Y) (t : X → Y) (a b : Set I) (h : Survives a r t) (hab : a⊆b) : Survives b r t := by obtain ⟨i,hi,h⟩:=h; exact ⟨i,hab hi,h⟩
theorem empty_no_survival (r : I → X → Y) (t : X → Y) : ¬ Survives ∅ r t := by simp [Survives]
def DistributedFunctionalRobustnessTarget (r : Set I → X → Y) (all : Set I) (target : X → Y) : Prop := ∀ i ∈ all, ∀ x, r (all\{i}) x=target x

end Knowledge.Emergence.RedundancyAndRobustness
