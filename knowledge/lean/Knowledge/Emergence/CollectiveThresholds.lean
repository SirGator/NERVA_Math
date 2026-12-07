import Mathlib

/-!
# Cooperative threshold activation and nonlinear superposition

Sources / inspiration: MATHLIB, DENDRITES, AVALANCHES.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Emergence.CollectiveThresholds

def active (θ x : ℝ) : Prop := θ≤x
def cooperative (θ a b : ℝ) : Prop := ¬ active θ a ∧ ¬ active θ b ∧ active θ (a+b)
def suppressive (θ exc inh : ℝ) : Prop := active θ exc ∧ ¬ active θ (exc-inh)
theorem cooperative_example : cooperative 1 (3/5) (3/5) := by norm_num [cooperative,active]
theorem suppression_example : suppressive 1 2 2 := by norm_num [suppressive,active]
theorem no_cooperative_with_nonpositive (θ a b : ℝ) (h : b≤0) : ¬ cooperative θ a b := by rintro ⟨ha,hb,hc⟩; unfold active at *; linarith
theorem cooperative_requires_positive (θ a b : ℝ) (h : cooperative θ a b) : 0<a ∧ 0<b := by rcases h with ⟨ha,hb,hc⟩; unfold active at *; constructor <;> linarith
def EmergentThresholdAssemblyTarget (drive : I → ℝ) (θ : ℝ) [Fintype I] : Prop := (∀ i, ¬ active θ (drive i)) ∧ active θ (∑ i, drive i)

end Knowledge.Emergence.CollectiveThresholds
