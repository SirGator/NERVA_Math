import Mathlib

/-!
# Double-well potentials and elementary bistability

Sources / inspiration: MATHLIB, HOPFIELD, BENNA.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.BistableDynamics

def potential (x : ℝ) : ℝ := (x^2-1)^2
def drift (x : ℝ) : ℝ := x-x^3
def step (η x : ℝ) : ℝ := x+η*drift x
def Fixed (η x : ℝ) : Prop := step η x = x
def BasinInvariant (η a b : ℝ) : Prop := ∀ x ∈ Set.Icc a b, step η x ∈ Set.Icc a b
theorem potential_nonnegative (x : ℝ) : 0 ≤ potential x := sq_nonneg _
theorem minima (x : ℝ) : potential x = 0 ↔ x = 1 ∨ x = -1 := by unfold potential; constructor <;> intro h; · have h' : x^2-1=0 := by nlinarith [sq_nonneg (x^2-1)]; exact (mul_eq_zero.mp (show (x-1)*(x+1)=0 by nlinarith)).imp (by intro h; linarith) (by intro h; linarith); · rcases h with rfl|rfl <;> norm_num
theorem fixed_positive (η : ℝ) : Fixed η 1 := by norm_num [Fixed,step,drift]
theorem fixed_negative (η : ℝ) : Fixed η (-1) := by norm_num [Fixed,step,drift]
theorem fixed_zero (η : ℝ) : Fixed η 0 := by simp [Fixed,step,drift]
theorem odd_step (η x : ℝ) : step η (-x) = -step η x := by unfold step drift; ring
def RobustBistabilityTarget (η δ : ℝ) : Prop := 0 < δ ∧ BasinInvariant η (1-δ) (1+δ) ∧ BasinInvariant η (-1-δ) (-1+δ)

end Knowledge.Mathematics.BistableDynamics
