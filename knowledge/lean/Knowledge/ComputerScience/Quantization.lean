import Mathlib

/-!
# Finite precision, saturation and encoding collisions

Sources / inspiration: MATHLIB, NERVA-CORE.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ComputerScience.Quantization

noncomputable def roundDown (x δ : ℝ) : ℝ := δ * (Int.floor (x/δ) : ℝ)
def saturate (lo hi x : ℝ) : ℝ := max lo (min hi x)
def ResolutionCollision (q : ℝ → C) : Prop := ∃ x y, x ≠ y ∧ q x = q y
def NumericRefinement (f g : S → ℝ) (ε : ℝ) : Prop := ∀ s, |f s-g s| ≤ ε

theorem saturate_upper (lo hi x : ℝ) (h : lo ≤ hi) : saturate lo hi x ≤ hi := max_le h (min_le_left _ _)
theorem saturate_lower (lo hi x : ℝ) : lo ≤ saturate lo hi x := le_max_left _ _
theorem saturate_inside (lo hi x : ℝ) (hl : lo ≤ x) (hh : x ≤ hi) : saturate lo hi x = x := by simp [saturate, min_eq_right hh, max_eq_right hl]
theorem saturation_collision (lo hi : ℝ) (h : lo ≤ hi) : ResolutionCollision (saturate lo hi) := by
  refine ⟨hi,hi+1,by linarith,?_⟩
  simp [saturate, min_eq_left (show hi ≤ hi+1 by linarith), max_eq_right h]
theorem collision_not_exact (q : ℝ → C) (h : ResolutionCollision q) : ¬ ∃ d : C → ℝ, ∀ x, d (q x) = x := by
  rintro ⟨d,hd⟩; obtain ⟨x,y,hne,he⟩ := h; apply hne; rw [← hd x, ← hd y, he]
theorem exact_implies_numeric (f : S → ℝ) (ε : ℝ) (h : 0 ≤ ε) : NumericRefinement f f ε := by intro s; simpa

end Knowledge.ComputerScience.Quantization
