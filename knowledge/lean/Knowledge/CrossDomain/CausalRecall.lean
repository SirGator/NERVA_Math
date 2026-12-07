import Mathlib

/-!
# Causal diagnostics for absent retrieval and intervention controls

Sources / inspiration: NERVA-DEFERRED, NERVA-RATEFIX, EFFECTOME.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.CrossDomain.CausalRecall

structure Probe where
  baseline : ℝ
  cue : ℝ
  reverse : ℝ
  balanced : ℝ
  blank : ℝ
  blankBaseline : ℝ

def Pass (p : Probe) (δ : ℝ) : Prop := p.baseline+δ ≤ p.cue ∧ p.reverse+δ ≤ p.cue ∧ p.balanced+δ ≤ p.cue ∧ p.blank ≤ p.blankBaseline
def Rescue (p q : Probe) (δ : ℝ) : Prop := ¬ Pass p δ ∧ Pass q δ
def NecessityEvidence (intact blocked : Probe) (δ : ℝ) : Prop := Pass intact δ ∧ ¬ Pass blocked δ

theorem blank_failure (p : Probe) (δ : ℝ) (h : p.blankBaseline < p.blank) : ¬ Pass p δ := by intro hp; exact (not_le_of_gt h) hp.2.2.2
theorem equal_balanced_fails (p : Probe) (δ : ℝ) (hd : 0 < δ) (h : p.balanced = p.cue) : ¬ Pass p δ := by intro hp; have hb := hp.2.2.1; rw [h] at hb; linarith
theorem stricter_pass_implies_looser (p : Probe) (a b : ℝ) (h : a ≤ b) (hb : Pass p b) : Pass p a := by
  obtain ⟨h1,h2,h3,h4⟩ := hb
  exact ⟨by linarith,by linarith,by linarith,h4⟩
theorem rescue_requires_changed_probe (p q : Probe) (δ : ℝ) (h : Rescue p q δ) : p ≠ q := by intro he; subst q; exact h.1 h.2
def SelectiveRescueTarget (untreated stimulated sham : Probe) (δ : ℝ) : Prop := Rescue untreated stimulated δ ∧ ¬ Pass sham δ

end Knowledge.CrossDomain.CausalRecall
