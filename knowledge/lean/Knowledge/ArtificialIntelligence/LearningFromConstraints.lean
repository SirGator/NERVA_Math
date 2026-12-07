import Mathlib

/-!
# Intersection of feasible parameter sets and incompatible experiences

Sources / inspiration: MATHLIB, NERVA-HORIZON.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.ArtificialIntelligence.LearningFromConstraints

noncomputable section

def Feasible (loss : H → T → ℝ) (tasks : Set T) (ε : ℝ) : Set H := {h | ∀ t ∈ tasks,loss h t ≤ ε}
theorem more_tasks_shrink (loss : H → T → ℝ) (a b : Set T) (ε : ℝ) (hab : a ⊆ b) : Feasible loss b ε ⊆ Feasible loss a ε := by intro h hh t ht; exact hh t (hab ht)
theorem union_feasible (loss : H → T → ℝ) (a b : Set T) (ε : ℝ) : Feasible loss (a ∪ b) ε=Feasible loss a ε ∩ Feasible loss b ε := by
  ext h; constructor
  · intro hh; exact ⟨fun t ht => hh t (Or.inl ht),fun t ht => hh t (Or.inr ht)⟩
  · intro hh t ht; rcases ht with ha|hb; exact hh.1 t ha; exact hh.2 t hb
theorem incompatible_no_joint (loss : H → T → ℝ) (a b : T) (ε : ℝ) (h : ∀ x, ε < loss x a ∨ ε < loss x b) : ¬∃ x,loss x a ≤ ε ∧ loss x b ≤ ε := by
  rintro ⟨x,ha,hb⟩; rcases h x with h₁|h₂; exact (not_lt_of_ge ha) h₁; exact (not_lt_of_ge hb) h₂

end

end Knowledge.ArtificialIntelligence.LearningFromConstraints
