import Mathlib

/-!
# Multiscale synapses, tagging, engrams and replay

Sources / inspiration: BENNA, CLS, ENGRAM, TAGGING, NERVA-HORIZON.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Neurobiology.Consolidation

structure Synapse where
  fast : ℝ
  slow : ℝ

def update («λ» ε pressure : ℝ) (s : Synapse) : Synapse :=
  ⟨s.fast + pressure - «λ»*(s.fast-s.slow), s.slow + ε*(s.fast-s.slow)⟩

def disagreement (s : Synapse) : ℝ := s.fast-s.slow

def retentionStep (ρ w : ℝ) : ℝ := ρ*w

def tagStep (ρ tag event : ℝ) : ℝ := ρ*tag+event

noncomputable def capture (tag resource θ : ℝ) : ℝ := if θ ≤ tag then resource else 0

def Engram (I : Type*) := Set I

def Overlap (a b : Engram I) : Prop := ∃ i, i ∈ a ∧ i ∈ b

def DisjointEngrams (a b : Engram I) : Prop := ∀ i, i ∈ a → i ∉ b

theorem disagreement_update («λ» ε p : ℝ) (s : Synapse) : disagreement (update «λ» ε p s) = (1-«λ»-ε)*disagreement s+p := by
  unfold disagreement update; simp; ring

theorem no_pressure_equilibrium («λ» ε w : ℝ) : update «λ» ε 0 ⟨w,w⟩ = ⟨w,w⟩ := by simp [update]

theorem weighted_total_change («λ» ε p : ℝ) (s : Synapse) :
    ε*(update «λ» ε p s).fast+«λ»*(update «λ» ε p s).slow = ε*s.fast+«λ»*s.slow+ε*p := by
  simp [update]; ring

theorem retention_iterated (ρ w : ℝ) (n : ℕ) : (retentionStep ρ)^[n] w = ρ^n*w := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [retentionStep, pow_succ]; ring

theorem no_capture_below_threshold (tag resource θ : ℝ) (h : tag < θ) : capture tag resource θ = 0 := by simp [capture,not_le.mpr h]

theorem disjoint_no_overlap (a b : Engram I) (h : DisjointEngrams a b) : ¬ Overlap a b := by
  rintro ⟨i,ha,hb⟩; exact h i ha hb

def LongTermStorageHypothesis (score : S → ℝ) (trajectory : ℕ → S) (δ : ℝ) : Prop := 0 < δ ∧ ∀ n, δ ≤ score (trajectory n)

def ReplayBenefitHypothesis (withReplay withoutReplay : S) (score : S → ℝ) : Prop := score withoutReplay < score withReplay

def ConsolidationPlasticityTarget (old new : S → ℝ) (before after : S) (ε g : ℝ) : Prop :=
  old before-ε ≤ old after ∧ new before+g ≤ new after ∧ 0 < g ∧ 0 ≤ ε

end Knowledge.Neurobiology.Consolidation
