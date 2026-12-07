import Mathlib

/-!
# Path accumulation and drift without landmarks

Sources / inspiration: MATHLIB, PATH-INTEGRATION.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Neurobiology.PathIntegration

def integrate (x : ℝ) (dx : List ℝ) : ℝ := x+dx.sum
theorem integrate_nil (x : ℝ) : integrate x [] = x := by simp [integrate]
theorem integrate_append (x : ℝ) (a b : List ℝ) : integrate x (a++b) = integrate (integrate x a) b := by simp [integrate,List.sum_append,add_assoc]
theorem integrate_bias (x y : ℝ) (a : List ℝ) : integrate x a-integrate y a = x-y := by unfold integrate; ring
theorem cancellation (x v : ℝ) : integrate x [v,-v] = x := by simp [integrate]
def landmark (α estimate actual : ℝ) : ℝ := estimate+α*(actual-estimate)
theorem landmark_error (α x y : ℝ) : landmark α x y-y = (1-α)*(x-y) := by unfold landmark; ring
def SelfOrganizedNavigationTarget (pos : S → ℝ) (step : S → ℝ → S) : Prop := ∀ s v, pos (step s v) = pos s+v

end Knowledge.Neurobiology.PathIntegration
