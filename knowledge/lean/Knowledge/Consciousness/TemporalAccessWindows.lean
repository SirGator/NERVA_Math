import Mathlib

/-!
# Temporal persistence of accessible contents, not phenomenal experience

Sources / inspiration: MATHLIB, GNWT, RPT.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Consciousness.TemporalAccessWindows

noncomputable section

def Available (start duration t : ℕ) : Prop := start≤t ∧ t<start+duration
theorem zero_duration (s t : ℕ) : ¬ Available s 0 t := by unfold Available; omega
theorem later_unavailable (s d t : ℕ) (h : s+d≤t) : ¬ Available s d t := by unfold Available; omega
theorem duration_monotone (s d e t : ℕ) (hde : d≤e) (h : Available s d t) : Available s e t := by unfold Available at *; omega
def JointAccessTarget (s₁ d₁ s₂ d₂ : ℕ) : Prop := ∃ t, Available s₁ d₁ t ∧ Available s₂ d₂ t
theorem disjoint_no_joint (s₁ d₁ s₂ d₂ : ℕ) (h : s₁+d₁ ≤ s₂) : ¬ JointAccessTarget s₁ d₁ s₂ d₂ := by rintro ⟨t,h₁,h₂⟩; unfold Available at *; omega

end

end Knowledge.Consciousness.TemporalAccessWindows
