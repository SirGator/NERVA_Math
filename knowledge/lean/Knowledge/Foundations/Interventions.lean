import Mathlib

/-!
# Counterfactuals, paired interventions and identification

Sources / inspiration: MATHLIB, EFFECTOME.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Foundations.Interventions

structure Experiment (S I Y : Type*) where
  initial : S
  intervene : I → S → S
  measure : S → Y

def outcome (e : Experiment S I Y) (i : I) : Y := e.measure (e.intervene i e.initial)
def contrast (e : Experiment S I ℝ) (a b : I) : ℝ := outcome e a - outcome e b
def NullEffect (e : Experiment S I Y) (a b : I) : Prop := outcome e a = outcome e b
def StateMatched (e f : Experiment S I Y) : Prop := e.initial = f.initial
def InterventionsCommute (f g : S → S) : Prop := ∀ s, f (g s) = g (f s)
def Mediates (f : S → M) (g : M → Y) (r : S → Y) : Prop := ∀ s, r s = g (f s)

theorem contrast_self (e : Experiment S I ℝ) (a : I) : contrast e a a = 0 := by simp [contrast]
theorem contrast_antisymm (e : Experiment S I ℝ) (a b : I) : contrast e a b = - contrast e b a := by unfold contrast; ring
theorem contrast_chain (e : Experiment S I ℝ) (a b c : I) : contrast e a c = contrast e a b + contrast e b c := by unfold contrast; ring
theorem null_iff_zero (e : Experiment S I ℝ) (a b : I) : NullEffect e a b ↔ contrast e a b = 0 := by simp [NullEffect, contrast, sub_eq_zero]
theorem same_mediator_same_outcome (f : S → M) (g : M → Y) (r : S → Y) (h : Mediates f g r) (x y : S) (he : f x = f y) : r x = r y := by rw [h x, h y, he]
def CausalIdentificationProblem (e : Experiment S I Y) (target : I → Prop) : Prop := ∀ a b, outcome e a = outcome e b → (target a ↔ target b)

end Knowledge.Foundations.Interventions
