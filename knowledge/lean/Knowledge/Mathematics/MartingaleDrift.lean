import Mathlib

/-!
# Conditional drift and bounded accumulation

Sources / inspiration: MATHLIB, ZENKE.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Mathematics.MartingaleDrift

def BoundedDrift (x : ℕ → ℝ) (δ : ℝ) : Prop := ∀ n, |x (n+1) - x n| ≤ δ
def NonpositiveDrift (x : ℕ → ℝ) : Prop := ∀ n, x (n+1) ≤ x n
theorem drift_upper (x : ℕ → ℝ) (δ : ℝ) (h : BoundedDrift x δ) (n : ℕ) : x n ≤ x 0 + n*δ := by
  induction n with
  | zero => simp
  | succ n ih => have hn := (abs_le.mp (h n)).2; push_cast; linarith
theorem drift_lower (x : ℕ → ℝ) (δ : ℝ) (h : BoundedDrift x δ) (n : ℕ) : x 0 - n*δ ≤ x n := by
  induction n with
  | zero => simp
  | succ n ih => have hn := (abs_le.mp (h n)).1; push_cast; linarith
theorem bounded_displacement (x : ℕ → ℝ) (δ : ℝ) (h : BoundedDrift x δ) (n : ℕ) : |x n - x 0| ≤ n*δ := abs_le.mpr ⟨by linarith [drift_lower x δ h n], by linarith [drift_upper x δ h n]⟩
theorem nonpositive_upper (x : ℕ → ℝ) (h : NonpositiveDrift x) (n : ℕ) : x n ≤ x 0 := by induction n with | zero => rfl | succ n ih => exact (h n).trans ih
def ConditionalMeanZeroTarget (expectedIncrement : ℕ → ℝ) : Prop := ∀ n, expectedIncrement n = 0

end Knowledge.Mathematics.MartingaleDrift
