import Mathlib

/-!
# Operational hypotheses for empirical interventions

Sources / inspiration: INHIBITION, DENDRITES, TAGGING, ENGRAM, CLS.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Neurobiology.EmpiricalModels

/-- A reported comparison is a data container, not proof of biological generality. -/
structure Comparison where
  treatment : ℝ
  control : ℝ
  sampleSize : ℕ

def PositiveEffect (r : Comparison) : Prop := r.control < r.treatment

def NegativeEffect (r : Comparison) : Prop := r.treatment < r.control

def NullDifference (r : Comparison) : Prop := r.treatment = r.control

def InhibitoryPlasticityBalanceHypothesis (r : Comparison) : Prop := PositiveEffect r

def DendriticCompartmentSelectivityHypothesis (r : Comparison) : Prop := PositiveEffect r

def SynapticTagCaptureHypothesis (r : Comparison) : Prop := PositiveEffect r

def EngramExcitabilityAllocationHypothesis (r : Comparison) : Prop := PositiveEffect r

def ReplayRetentionHypothesis (r : Comparison) : Prop := PositiveEffect r

def ModulatorTimingHypothesis (early late : Comparison) : Prop := early.treatment-early.control ≠ late.treatment-late.control

theorem null_not_positive (r : Comparison) (h : NullDifference r) : ¬ PositiveEffect r := by
  unfold NullDifference at h; simp [PositiveEffect,h]

theorem opposing_effects_incompatible (r : Comparison) : ¬ (PositiveEffect r ∧ NegativeEffect r) := by
  rintro ⟨hp,hn⟩; exact (lt_asymm hp) hn

end Knowledge.Neurobiology.EmpiricalModels
