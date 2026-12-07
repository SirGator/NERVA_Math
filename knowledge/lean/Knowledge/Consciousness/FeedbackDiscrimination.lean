import Mathlib

/-!
# Feedback edges versus causal effectiveness

Sources / inspiration: MATHLIB, RPT, IIT.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Consciousness.FeedbackDiscrimination

noncomputable section

def step (a b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (a*x.2,b*x.1)
theorem two_step (a b : ℝ) (x : ℝ × ℝ) : step a b (step a b x)=(a*b*x.1,a*b*x.2) := by ext <;> simp [step] <;> ring
theorem broken_loop (a : ℝ) (x : ℝ × ℝ) : step a 0 (step a 0 x)=(0,0) := by simp [step]
theorem reciprocal_effect (a b : ℝ) (h : a*b≠0) : step a b (step a b (1,0))≠step a b (step a b (0,0)) := by
  intro he; have hf := congrArg Prod.fst he; simp [step] at hf; exact h hf
def ConsciousAccessHypothesis (network : N) (indicator : N → Prop) (experience : N → Prop) : Prop := indicator network → experience network

end

end Knowledge.Consciousness.FeedbackDiscrimination
