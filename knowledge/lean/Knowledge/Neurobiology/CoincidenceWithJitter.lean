import Mathlib

/-!
# Coincidence detection under arrival jitter

Sources / inspiration: MATHLIB, POLYCHRONY, STDP.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Neurobiology.CoincidenceWithJitter

def Coincident (window t₁ t₂ : ℝ) : Prop := |t₁-t₂|≤window
theorem jitter_bound (t₁ t₂ e₁ e₂ : ℝ) : |(t₁+e₁)-(t₂+e₂)|≤|t₁-t₂|+|e₁|+|e₂| := by
  rw [show t₁+e₁-(t₂+e₂)=(t₁-t₂)+(e₁-e₂) by ring]
  have h₁ := abs_add (t₁-t₂) (e₁-e₂); have h₂ := abs_sub e₁ e₂; linarith
theorem robust_coincidence (w t₁ t₂ e₁ e₂ : ℝ) (h : |t₁-t₂|+|e₁|+|e₂|≤w) : Coincident w (t₁+e₁) (t₂+e₂) := le_trans (jitter_bound _ _ _ _) h
theorem shared_jitter_invariant (w t₁ t₂ e : ℝ) : Coincident w (t₁+e) (t₂+e) ↔ Coincident w t₁ t₂ := by unfold Coincident; rw [show t₁+e-(t₂+e)=t₁-t₂ by ring]
def TimingToleranceTarget (w t₁ t₂ δ : ℝ) : Prop := ∀ e₁ e₂, |e₁|≤δ → |e₂|≤δ → Coincident w (t₁+e₁) (t₂+e₂)

end Knowledge.Neurobiology.CoincidenceWithJitter
