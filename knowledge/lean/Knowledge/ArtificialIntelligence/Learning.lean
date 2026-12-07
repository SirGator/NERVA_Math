import Mathlib

/-!
# Acquisition, retention and continual plasticity

Sources / inspiration: PLASTICITY, NERVA-FRAME, NERVA-COUPLING.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.ArtificialIntelligence.Learning

structure Learner (S X Y : Type*) where
  step : S → X → S
  predict : S → X → Y

def Loss (metric : Y → Y → ℝ) (pred target : X → Y) (x : X) : ℝ := metric (pred x) (target x)

def Acquisition (score : S → ℝ) (before after : S) (gap : ℝ) : Prop := 0 < gap ∧ score before + gap ≤ score after

def Retention (score : S → ℝ) (learned later : S) (ε : ℝ) : Prop := 0 ≤ ε ∧ score learned - ε ≤ score later

def Forgetting (score : S → ℝ) (learned later : S) (gap : ℝ) : Prop := 0 < gap ∧ score later + gap ≤ score learned

def SelectiveAcquisition (matched control : S → ℝ) (before after : S) (gap : ℝ) : Prop :=
  Acquisition matched before after gap ∧ control after ≤ control before

def JointAcquisition (a b : S → ℝ) (s₀ s₁ s₂ : S) (gap ε : ℝ) : Prop :=
  Acquisition a s₀ s₁ gap ∧ Acquisition b s₁ s₂ gap ∧ Retention a s₁ s₂ ε

def PlasticAt (step : S → X → S) (score : S → ℝ) (s : S) (gap : ℝ) : Prop := ∃ x, Acquisition score s (step s x) gap

def Frozen (step : S → X → S) (s : S) : Prop := ∀ x, step s x = s

def StablePlasticity (step : S → X → S) (score : S → ℝ) (states : Set S) (gap : ℝ) : Prop := ∀ s ∈ states, PlasticAt step score s gap

def BoundedScore (score : S → ℝ) (B : ℝ) : Prop := ∀ s, |score s| ≤ B

theorem acquisition_changes_state (score : S → ℝ) (a b : S) (g : ℝ) (h : Acquisition score a b g) : a ≠ b := by
  intro he; subst b; rcases h with ⟨hg,hs⟩; linarith

theorem frozen_no_plasticity (step : S → X → S) (score : S → ℝ) (s : S) (g : ℝ) (h : Frozen step s) : ¬ PlasticAt step score s g := by
  rintro ⟨x,hx⟩; exact acquisition_changes_state score s (step s x) g hx (h x).symm

theorem retention_excludes_large_forgetting (score : S → ℝ) (a b : S) (ε g : ℝ)
    (hr : Retention score a b ε) (hg : ε < g) : ¬ Forgetting score a b g := by
  rintro ⟨_,hf⟩; have hh := hr.2; linarith

theorem retention_composes (score : S → ℝ) (a b c : S) (ε₁ ε₂ : ℝ)
    (h₁ : Retention score a b ε₁) (h₂ : Retention score b c ε₂) : Retention score a c (ε₁+ε₂) := by
  rcases h₁ with ⟨ha,hb⟩; rcases h₂ with ⟨hc,hd⟩; constructor <;> linarith

theorem joint_old_score_lower (a b : S → ℝ) (s₀ s₁ s₂ : S) (g ε : ℝ)
    (h : JointAcquisition a b s₀ s₁ s₂ g ε) : a s₀ + g - ε ≤ a s₂ := by
  have ha := h.1.2; have hr := h.2.2.2; linarith

theorem bounded_acquisition_gap (score : S → ℝ) (B : ℝ) (a b : S) (g : ℝ)
    (hb : BoundedScore score B) (ha : Acquisition score a b g) : g ≤ 2*B := by
  have h₁ := (abs_le.mp (hb a)).1; have h₂ := (abs_le.mp (hb b)).2; have h₃ := ha.2; linarith

def LifelongLearningTarget (step : S → X → S) (scores : ℕ → S → ℝ) (states : ℕ → S) (gap ε : ℝ) : Prop :=
  (∀ n, ∃ x, step (states n) x = states (n+1)) ∧
  (∀ n, Acquisition (scores n) (states n) (states (n+1)) gap) ∧
  (∀ n m, n < m → Retention (scores n) (states (n+1)) (states m) ε)

end Knowledge.ArtificialIntelligence.Learning
