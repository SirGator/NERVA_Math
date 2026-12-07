import Mathlib

/-!
# Necessary conditions for native recall and diagnostic separation

Sources / inspiration: MATHLIB, NERVA-DEFERRED, NERVA-RATEFIX.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.CrossDomain.NativeRecallDiagnostic

structure Probe where
  target : ℝ
  alternate : ℝ
  baseline : ℝ
  balanced : ℝ
  blank : ℝ
  blankLimit : ℝ
def Pass (p : Probe) (δ : ℝ) : Prop := p.alternate+δ ≤ p.target ∧ p.baseline+δ ≤ p.target ∧ p.balanced+δ ≤ p.target ∧ p.blank ≤ p.blankLimit
theorem pass_requires_target_positive (p : Probe) (δ : ℝ) (hd : 0 < δ) (ha : 0 ≤ p.alternate) (hp : Pass p δ) : 0 < p.target := by linarith [hp.1]
theorem silent_target_fails (p : Probe) (δ : ℝ) (hd : 0 < δ) (ha : 0 ≤ p.alternate) (hs : p.target = 0) : ¬ Pass p δ := by intro h; have hp := pass_requires_target_positive p δ hd ha h; linarith
theorem pass_implies_smaller_margin (p : Probe) (δ ε : ℝ) (h : ε ≤ δ) (hp : Pass p δ) : Pass p ε := by obtain ⟨ha,hb,hc,hd⟩ := hp; exact ⟨by linarith,by linarith,by linarith,hd⟩
def ForcedPathDiagnosticTarget (native forced : Probe) (δ : ℝ) : Prop := ¬ Pass native δ ∧ Pass forced δ

end Knowledge.CrossDomain.NativeRecallDiagnostic
