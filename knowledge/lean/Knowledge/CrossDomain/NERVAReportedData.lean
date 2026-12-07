import Mathlib

/-!
# Published NERVA counts and arithmetic consequences

Sources / inspiration: NERVA-DEFERRED, NERVA-RATEFIX.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.CrossDomain.NERVAReportedData

/-- Manually transcribed counts from the published 2026-11-25 experiment reports.
    Arithmetic theorems concern these constants, NOT validity of the original experiment. -/
structure Arm where
  aHits : ℕ
  aTotal : ℕ
  bHits : ℕ
  bTotal : ℕ
  jointHits : ℕ
  jointTotal : Option ℕ

def immediate : Arm := ⟨1,24,3,60,0,some 24⟩
def lead : Arm := ⟨1,24,2,60,0,some 24⟩
def deferred : Arm := ⟨0,24,0,60,0,some 24⟩
def deferredLead : Arm := ⟨0,24,0,60,0,some 24⟩
def nativeRate : Arm := ⟨0,16,1,16,0,none⟩
def correctedRate : Arm := ⟨0,16,1,16,0,none⟩
def aSilent : ℕ := 20
def bSilent : ℕ := 51

theorem no_joint_hit_deferred_experiment : ∀ arm ∈ [immediate,lead,deferred,deferredLead], arm.jointHits = 0 := by
  intro arm h; simp [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem immediate_more_b_hits_than_deferred : deferred.bHits < immediate.bHits := by decide

theorem immediate_more_a_hits_than_deferred : deferred.aHits < immediate.aHits := by decide

theorem ratefix_same_reported_hits : nativeRate.aHits = correctedRate.aHits ∧ nativeRate.bHits = correctedRate.bHits := by decide

theorem most_a_pools_silent : 24 < 2*aSilent := by decide

theorem most_b_pools_silent : 60 < 2*bSilent := by decide

def GeneralizesBeyondReportedSeedsHypothesis (effect : ℕ → ℝ) : Prop := ∀ seed, 0 < effect seed

end Knowledge.CrossDomain.NERVAReportedData
