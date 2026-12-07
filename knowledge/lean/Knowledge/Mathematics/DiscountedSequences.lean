import Mathlib

/-!
# Discounted finite occupancy and truncation identities

Sources / inspiration: MATHLIB, SUCCESSOR.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.DiscountedSequences

def discounted (γ : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => x + γ * discounted γ xs
theorem discounted_cons (γ x : ℝ) (xs : List ℝ) : discounted γ (x :: xs) = x + γ * discounted γ xs := rfl
theorem discounted_append (γ : ℝ) (xs ys : List ℝ) : discounted γ (xs ++ ys) = discounted γ xs + γ ^ xs.length * discounted γ ys := by
  induction xs with
  | nil => simp [discounted]
  | cons x xs ih => simp [discounted, ih, pow_succ]; ring
theorem discounted_zero (x : ℝ) (xs : List ℝ) : discounted 0 (x :: xs) = x := by simp [discounted]
theorem discounted_nonnegative (γ : ℝ) (hγ : 0 ≤ γ) (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ discounted γ xs := by
  induction xs with
  | nil => simp [discounted]
  | cons x xs ih => exact add_nonneg (hx x (by simp)) (mul_nonneg hγ (ih (by intro y hy; exact hx y (by simp [hy]))))
def TailToleranceTarget (γ ε : ℝ) (xs ys : List ℝ) : Prop := |γ ^ xs.length * discounted γ ys| ≤ ε

end Knowledge.Mathematics.DiscountedSequences
