import Mathlib
import Knowledge.ArtificialIntelligence.Learning
import Knowledge.Foundations.Locality

/-!
# Linking experiment gates to mathematical constraints

Sources / inspiration: NERVA-DEFERRED, NERVA-RATEFIX, NERVA-COUPLING, PLASTICITY.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.CrossDomain.PlasticityAndStability

open Knowledge.ArtificialIntelligence.Learning
open Knowledge.Foundations.Locality

def GapAgainstControls (matched before reverse balanced : ℝ) (gap : ℝ) : Prop :=
  0 < gap ∧ before+gap ≤ matched ∧ reverse+gap ≤ matched ∧ balanced+gap ≤ matched

def NoBlankIncrease (baseline blank : ℝ) : Prop := blank ≤ baseline

def NativeAssociationGate (matched before reverse balanced blank baseline gap : ℝ) : Prop :=
  GapAgainstControls matched before reverse balanced gap ∧ NoBlankIncrease baseline blank

theorem balanced_equal_fails (matched before reverse gap : ℝ) : ¬ GapAgainstControls matched before reverse matched gap := by
  rintro ⟨hg,_,_,hb⟩; linarith

theorem no_response_fails (before reverse balanced gap : ℝ) (hb : 0 ≤ before) : ¬ GapAgainstControls 0 before reverse balanced gap := by
  rintro ⟨hg,h,_,_⟩; linarith

theorem joint_gate_requires_both (a b retain : Prop) (h : a ∧ b ∧ retain) : a ∧ b := ⟨h.1,h.2.1⟩

def Interference (oldScore : S → ℝ) (before after : S) (ε : ℝ) : Prop := oldScore after < oldScore before-ε

theorem retention_excludes_interference (score : S → ℝ) (a b : S) (ε : ℝ) (h : Retention score a b ε) : ¬ Interference score a b ε := by
  exact not_lt.mpr h.2

def CausalRescue (control treatment : S) (score : S → ℝ) (gap : ℝ) : Prop := 0 < gap ∧ score control+gap ≤ score treatment

def MatchedExposure (countsA countsB : X → ℕ) : Prop := ∀ x, countsA x = countsB x

def LocalInformationSufficiencyTarget (observe : S → L) (desired : S → A) : Prop := FactorsThrough observe desired

def StabilityPlasticityTradeoffClaim (score : S → ℝ) (B : ℝ) (a b : S) (gap : ℝ) : Prop := BoundedScore score B → Acquisition score a b gap → gap ≤ 2*B

end Knowledge.CrossDomain.PlasticityAndStability
