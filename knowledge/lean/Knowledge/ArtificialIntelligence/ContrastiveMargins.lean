import Mathlib

/-!
# Negative controls and selective learning scores

Sources / inspiration: MATHLIB, NERVA-DEFERRED.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.ArtificialIntelligence.ContrastiveMargins

def Selective (test baseline reverse balanced : ℝ) (δ : ℝ) : Prop := δ ≤ test-baseline ∧ δ ≤ test-reverse ∧ δ ≤ test-balanced
theorem selective_beats_balanced (t b r c δ : ℝ) (h : Selective t b r c δ) (hp : 0 < δ) : c < t := by unfold Selective at h; linarith [h.2.2]
theorem uniform_boost_no_change (t b r c k δ : ℝ) : Selective (t+k) (b+k) (r+k) (c+k) δ ↔ Selective t b r c δ := by
  unfold Selective; have h₁ : t+k-(b+k)=t-b := by ring
  have h₂ : t+k-(r+k)=t-r := by ring
  have h₃ : t+k-(c+k)=t-c := by ring
  rw [h₁,h₂,h₃]
theorem no_gain_no_selection (t r c δ : ℝ) (hp : 0 < δ) : ¬ Selective t t r c δ := by intro h; unfold Selective at h; linarith [h.1]
def SequentialSelectiveTarget (a₀ a₁ a₂ b₀ b₂ : ℝ) (δ ε : ℝ) : Prop := δ ≤ a₁-a₀ ∧ δ ≤ b₂-b₀ ∧ a₁-ε ≤ a₂

end Knowledge.ArtificialIntelligence.ContrastiveMargins
