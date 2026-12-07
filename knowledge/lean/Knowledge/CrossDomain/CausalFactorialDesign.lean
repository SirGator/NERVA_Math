import Mathlib

/-!
# Paired two-factor intervention contrasts and ambiguity

Sources / inspiration: MATHLIB, NERVA-DEFERRED, EFFECTOME.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.CrossDomain.CausalFactorialDesign

structure Factorial where
  control : ℝ
  factorA : ℝ
  factorB : ℝ
  both : ℝ
def mainA (f : Factorial) : ℝ := f.factorA-f.control
def mainB (f : Factorial) : ℝ := f.factorB-f.control
def interaction (f : Factorial) : ℝ := f.both-f.factorA-f.factorB+f.control
def Additive (f : Factorial) : Prop := f.both=f.factorA+f.factorB-f.control
theorem interaction_zero_iff (f : Factorial) : interaction f=0 ↔ Additive f := by unfold interaction Additive; constructor <;> intro h <;> linarith
theorem total_effect_decomposition (f : Factorial) : f.both-f.control=mainA f+mainB f+interaction f := by unfold mainA mainB interaction; ring
theorem second_context_A (f : Factorial) : f.both-f.factorB=mainA f+interaction f := by unfold mainA interaction; ring
theorem positive_interaction_changes_effect (f : Factorial) (h : 0<interaction f) : mainA f<f.both-f.factorB := by rw [second_context_A]; linarith
def CausalIsolationTarget (f : Factorial) (δ : ℝ) : Prop := δ≤mainA f ∧ mainB f=0 ∧ interaction f=0

end Knowledge.CrossDomain.CausalFactorialDesign
