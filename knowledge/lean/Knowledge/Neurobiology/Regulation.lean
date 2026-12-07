import Mathlib

/-!
# Homeostasis, inhibitory plasticity and structural regulation

Sources / inspiration: ZENKE, INHIBITION, NERVA-CORE, NERVA-DEFERRED.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Neurobiology.Regulation

def rateStep (α rate spike : ℝ) : ℝ := (1-α)*rate + α*spike

def rateError (target observed : ℝ) : ℝ := target-observed

def inhibitoryUpdate (η w post target : ℝ) : ℝ := w+η*(post-target)

def gain (m x : ℝ) : ℝ := m*x

def budget [Fintype I] (w : I → ℝ) : ℝ := ∑ i, |w i|

def Budgeted [Fintype I] (w : I → ℝ) (B : ℝ) : Prop := budget w ≤ B

noncomputable def structuralStep (θ evidence : ℝ) (existsEdge : Bool) : Bool := if θ ≤ evidence then true else existsEdge

def PruningAllowed (θ activity : ℝ) : Prop := activity < θ

theorem rate_fixed (α x : ℝ) : rateStep α x x = x := by unfold rateStep; ring

theorem rate_error_factor (α rate spike : ℝ) : rateStep α rate spike-spike = (1-α)*(rate-spike) := by unfold rateStep; ring

theorem inhibition_increase (η w post target : ℝ) (hη : 0 ≤ η) (h : target ≤ post) : w ≤ inhibitoryUpdate η w post target := by
  unfold inhibitoryUpdate; nlinarith [mul_nonneg hη (sub_nonneg.mpr h)]

theorem modulator_silences (x : ℝ) : gain 0 x = 0 := by simp [gain]

theorem growth_above_threshold (θ e : ℝ) (old : Bool) (h : θ ≤ e) : structuralStep θ e old = true := by simp [structuralStep,h]

theorem growth_retains_existing (θ e : ℝ) : structuralStep θ e true = true := by unfold structuralStep; split <;> rfl

def CompetitionDoesNotReviveTarget (f : (I → ℝ) → I → ℝ) : Prop := ∀ w i, w i = 0 → f w i = 0

def BalancedActivityTarget (exc inh : ℝ) (ε : ℝ) : Prop := 0 ≤ ε ∧ |exc-inh| ≤ ε

def HomeostasisPlasticityCompatibilityHypothesis (activity score : S → ℝ) (step : S → X → S) (target ε gap : ℝ) : Prop :=
  ∃ s x, |activity (step s x)-target| ≤ ε ∧ score s+gap ≤ score (step s x) ∧ 0 < gap

end Knowledge.Neurobiology.Regulation
