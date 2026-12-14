import Mathlib

/-!
For a candidate connection the radial bounds depend on its squared
Euclidean displacement. The x-index forms a slab before checking the
distance and running temporal selection. History and weights are held
fixed in this geometric model.
-/
namespace Research.RadialTissueGrowth

def distanceSquared (dx dy dz : ℝ) : ℝ := dx ^ 2 + dy ^ 2 + dz ^ 2

def eligible (inner outer dx dy dz : ℝ) : Prop :=
  inner ^ 2 ≤ distanceSquared dx dy dz ∧ distanceSquared dx dy dz ≤ outer ^ 2

theorem reflection_preserves_eligibility (inner outer dx dy dz : ℝ) :
    eligible inner outer (-dx) dy dz ↔ eligible inner outer dx dy dz := by
  simp [eligible, distanceSquared]

/-- Reversing the source and target preserves the geometric predicate.
A separate local evidence check can still prefer one direction. -/
theorem reverse_preserves_eligibility (inner outer dx dy dz : ℝ) :
    eligible inner outer (-dx) (-dy) (-dz) ↔ eligible inner outer dx dy dz := by
  simp [eligible, distanceSquared]

/-- The symmetric coordinate slab includes every point in the radial
search. The later Euclidean check filters the corners of the slab. -/
theorem slab_keeps_eligible {inner outer dx dy dz : ℝ} (hOuter : 0 ≤ outer)
    (hEligible : eligible inner outer dx dy dz) : |dx| ≤ outer := by
  have hSquared : dx ^ 2 ≤ outer ^ 2 := by
    have hBound := hEligible.2
    unfold distanceSquared at hBound
    linarith [sq_nonneg dy, sq_nonneg dz]
  exact abs_le_of_sq_le_sq hSquared hOuter

/-- Two cells at a permitted distance can be mutual candidates. -/
theorem permitted_reciprocal_pair {inner outer gap : ℝ}
    (hInner : 0 ≤ inner) (hGap : inner ≤ gap) (hOuter : gap ≤ outer) :
    eligible inner outer gap 0 0 ∧ eligible inner outer (-gap) 0 0 := by
  have hEligible : eligible inner outer gap 0 0 := by
    simp only [eligible, distanceSquared, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact ⟨pow_le_pow_left₀ hInner hGap 2, pow_le_pow_left₀ (hInner.trans hGap) hOuter 2⟩
  exact ⟨hEligible, (reflection_preserves_eligibility inner outer gap 0 0).mpr hEligible⟩

def temporalLead (forward reverse : ℤ) : Prop := max 0 reverse < forward

/-- At the same lag in the same window, a positive strict lead selects
one of the two orderings exactly when their scores differ and the larger
score is positive. Other windows can supply different evidence. -/
theorem temporal_choice_iff (forward reverse : ℤ) :
    (temporalLead forward reverse ∨ temporalLead reverse forward) ↔
      forward ≠ reverse ∧ 0 < max forward reverse := by
  simp only [temporalLead, max_lt_iff]
  constructor
  · intro h
    rcases h with ⟨hPositive, hOrder⟩ | ⟨hPositive, hOrder⟩
    · exact ⟨hOrder.ne', hPositive.trans_le (le_max_left _ _)⟩
    · exact ⟨hOrder.ne, hPositive.trans_le (le_max_right _ _)⟩
  · rintro ⟨hDistinct, hPositive⟩
    rcases lt_or_gt_of_ne hDistinct with hOrder | hOrder
    · exact Or.inr ⟨by simpa [max_eq_right hOrder.le] using hPositive, hOrder⟩
    · exact Or.inl ⟨by simpa [max_eq_left hOrder.le] using hPositive, hOrder⟩

end Research.RadialTissueGrowth
