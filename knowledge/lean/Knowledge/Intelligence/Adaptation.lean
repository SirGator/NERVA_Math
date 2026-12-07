import Mathlib

/-!
# Skill acquisition, transfer, abstraction and sample efficiency

Sources / inspiration: CHOLLET, LEGG.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Intelligence.Adaptation

structure Task (X Y : Type*) where
  target : X → Y
  tests : Set X

def Solves (f : X → Y) (t : Task X Y) : Prop := ∀ x ∈ t.tests, f x = t.target x

def SkillSet (f : X → Y) (tasks : Set (Task X Y)) : Set (Task X Y) := {t | t ∈ tasks ∧ Solves f t}

def Adaptive (learn : S → List X → S) (predict : S → X → Y) (task : Task X Y) (initial : S) (budget : ℕ) : Prop :=
  ∃ experiences : List X, experiences.length ≤ budget ∧ Solves (predict (learn initial experiences)) task

def Transfer (score : S → ℝ) (trained baseline : S) (gap : ℝ) : Prop := 0 < gap ∧ score baseline+gap ≤ score trained

def SampleEfficient (cost : S → ℕ) (success : S → Prop) (budget : ℕ) : Prop := ∃ s, success s ∧ cost s ≤ budget

def Abstracts (repr : X → Z) (equivalent : X → X → Prop) : Prop := ∀ a b, equivalent a b ↔ repr a = repr b

theorem abstract_reflexivity (repr : X → Z) (r : X → X → Prop) (h : Abstracts repr r) : ∀ a, r a a := by intro a; exact (h a a).mpr rfl

theorem abstract_transitivity (repr : X → Z) (r : X → X → Prop) (h : Abstracts repr r) : ∀ a b c, r a b → r b c → r a c := by
  intro a b c hab hbc; exact (h a c).mpr (((h a b).mp hab).trans ((h b c).mp hbc))
theorem larger_budget_preserves_efficiency (cost : S → ℕ) (success : S → Prop) (a b : ℕ)
    (h : a ≤ b) (ha : SampleEfficient cost success a) : SampleEfficient cost success b := by
  obtain ⟨s,hs,hc⟩ := ha; exact ⟨s,hs,le_trans hc h⟩

theorem larger_task_set_monotone (f : X → Y) (a b : Set (Task X Y)) (h : a ⊆ b) : SkillSet f a ⊆ SkillSet f b := by
  intro t ht; exact ⟨h ht.1,ht.2⟩

def ZeroShotTarget (predict : S → X → Y) (s : S) (unseen : Set (Task X Y)) : Prop := ∀ t ∈ unseen, Solves (predict s) t

def GeneralIntelligenceTarget (predict : S → X → Y) (learn : S → List X → S) (s : S) (tasks : Set (Task X Y)) (budget : ℕ) : Prop :=
  ∀ t ∈ tasks, Adaptive learn predict t s budget

end Knowledge.Intelligence.Adaptation
