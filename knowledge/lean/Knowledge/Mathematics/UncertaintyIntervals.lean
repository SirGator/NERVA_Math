import Mathlib

/-!
# Robust prediction using intervals and intersecting constraints

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.UncertaintyIntervals

noncomputable section

def Consistent (lo hi x : ℝ) : Prop := lo≤x ∧ x≤hi
def radius (lo hi : ℝ) : ℝ := (hi-lo)/2
def center (lo hi : ℝ) : ℝ := (hi+lo)/2
theorem interval_radius (lo hi x : ℝ) (h : Consistent lo hi x) : |x-center lo hi|≤radius lo hi := by
  rcases h with ⟨hl,hh⟩; unfold center radius; apply abs_le.mpr; constructor <;> linarith
theorem intersection (a b c d x : ℝ) : Consistent a b x ∧ Consistent c d x ↔ Consistent (max a c) (min b d) x := by
  unfold Consistent; simp only [max_le_iff,le_min_iff]; tauto
theorem incompatible_intervals (a b c d : ℝ) (h : b<c) : ¬ ∃ x, Consistent a b x ∧ Consistent c d x := by
  rintro ⟨x,⟨_,hb⟩,⟨hc,_⟩⟩; linarith

end

end Knowledge.Mathematics.UncertaintyIntervals
