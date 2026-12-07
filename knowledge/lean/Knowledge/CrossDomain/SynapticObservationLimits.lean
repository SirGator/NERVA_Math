import Knowledge.Neurobiology.TripletPlasticity
import Knowledge.ArtificialIntelligence.LocalErrorBounds

/-!
# Triplet sensitivity and local observation completeness

Sources / inspiration: TRIPLET, NERVA-COUPLING, MATHLIB.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.CrossDomain.SynapticObservationLimits

open Knowledge.Neurobiology.TripletPlasticity
open Knowledge.ArtificialIntelligence.LocalErrorBounds
theorem same_pair_distinct_triplet (a b : ℝ) (hb : b ≠ 0) : pair a 1 1 = pair a 1 1 ∧ triplet a b 1 1 0 ≠ triplet a b 1 1 1 := by
  constructor; · rfl
  · intro h; unfold triplet at h; simp at h; exact hb (by linarith)
theorem pair_only_error_bound (a b p : ℝ) : |b|/2 ≤ max |p-triplet a b 1 1 0| |p-triplet a b 1 1 1| := by
  have h := worst_error_lower_bound p (triplet a b 1 1 0) (triplet a b 1 1 1)
  unfold worstError triplet at h ⊢; simp at h ⊢
  have he : a-(a+b) = -b := by ring
  rw [he,abs_neg] at h; exact h
def HigherOrderPlasticityTarget (rule : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) : Prop := ∀ x y z, rule x y z = triplet a b x y z

end Knowledge.CrossDomain.SynapticObservationLimits
