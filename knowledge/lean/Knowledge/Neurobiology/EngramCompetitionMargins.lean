import Mathlib

/-!
# Allocation robustness under bounded changes of excitability and drive

Sources / inspiration: MATHLIB, ENGRAM.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Neurobiology.EngramCompetitionMargins

noncomputable section

def recruitScore (exc drive inhibition : ℝ) := exc+drive-inhibition
theorem score_difference (e₁ e₂ d₁ d₂ i₁ i₂ : ℝ) : recruitScore e₁ d₁ i₁-recruitScore e₂ d₂ i₂=(e₁-e₂)+(d₁-d₂)-(i₁-i₂) := by unfold recruitScore; ring
theorem robust_winner (a b da db r : ℝ) (ha : -r≤da) (hb : db≤r) (h : b+2*r<a) : b+db<a+da := by linarith
theorem equal_excitation_competition (e d i j : ℝ) (h : i<j) : recruitScore e d j<recruitScore e d i := by unfold recruitScore; linarith

end

end Knowledge.Neurobiology.EngramCompetitionMargins
