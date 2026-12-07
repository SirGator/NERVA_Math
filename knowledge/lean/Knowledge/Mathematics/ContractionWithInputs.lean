import Mathlib

/-!
# Input-to-state incremental stability in a metric space

Sources / inspiration: MATHLIB, FADING.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.Mathematics.ContractionWithInputs

noncomputable section

def trajectory (f : S → U → S) (s : S) (u : ℕ → U) : ℕ → S
  | 0 => s
  | n+1 => f (trajectory f s u n) (u n)
theorem one_step_bound [PseudoMetricSpace S] [PseudoMetricSpace U] (f : S → U → S) (a b : S) (u v : U) (q k : ℝ)
    (hs : ∀ x y z, dist (f x z) (f y z) ≤ q * dist x y)
    (hi : ∀ x z w, dist (f x z) (f x w) ≤ k * dist z w) :
    dist (f a u) (f b v) ≤ q * dist a b + k * dist u v := by
  calc
    dist (f a u) (f b v) ≤ dist (f a u) (f b u) + dist (f b u) (f b v) := dist_triangle _ _ _
    _ ≤ _ := add_le_add (hs a b u) (hi b u v)
theorem invariant_error_tube [PseudoMetricSpace S] (f : S → U → S) (s t : S) (u v : ℕ → U) (q δ B : ℝ)
    (hq : 0 ≤ q) (hb : q*B+δ ≤ B) (h0 : dist s t ≤ B)
    (hstep : ∀ n x y, dist (f x (u n)) (f y (v n)) ≤ q*dist x y+δ) :
    ∀ n, dist (trajectory f s u n) (trajectory f t v n) ≤ B := by
  intro n; induction n with
  | zero => exact h0
  | succ n ih =>
    change dist (f (trajectory f s u n) (u n)) (f (trajectory f t v n) (v n)) ≤ B
    exact (hstep n _ _).trans ((add_le_add_right (mul_le_mul_of_nonneg_left ih hq) δ).trans hb)

end

end Knowledge.Mathematics.ContractionWithInputs
