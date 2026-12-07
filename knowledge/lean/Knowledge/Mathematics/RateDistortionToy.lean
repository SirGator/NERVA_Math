import Mathlib

/-!
# Finite reconstruction and distortion budget

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.Mathematics.RateDistortionToy

def distortion (x y : ℝ) : ℝ := |x-y|
def Within (decode : C → ℝ) (encode : ℝ → C) (δ : ℝ) : Prop := ∀ x, distortion x (decode (encode x)) ≤ δ
theorem distortion_nonneg (x y : ℝ) : 0 ≤ distortion x y := abs_nonneg _
theorem midpoint_equal_error (x y : ℝ) : distortion x ((x+y)/2) = distortion y ((x+y)/2) := by unfold distortion; rw [show y-(x+y)/2 = -(x-(x+y)/2) by ring,abs_neg]
theorem shared_code_distance (e : ℝ → C) (d : C → ℝ) (δ x y : ℝ) (h : Within d e δ) (he : e x = e y) : |x-y| ≤ 2*δ := by
  have hx := h x; have hy := h y; unfold distortion at hx hy; rw [he] at hx
  calc
    |x-y| = |(x-d (e y))+(d (e y)-y)| := by congr 1; ring
    _ ≤ |x-d (e y)|+|d (e y)-y| := abs_add_le _ _
    _ ≤ 2*δ := by rw [abs_sub_comm (d (e y)) y]; linarith
def FiniteDistortionTarget (e : ℝ → C) (d : C → ℝ) (s : Set ℝ) (δ : ℝ) : Prop := ∀ x ∈ s, distortion x (d (e x)) ≤ δ

end Knowledge.Mathematics.RateDistortionToy
