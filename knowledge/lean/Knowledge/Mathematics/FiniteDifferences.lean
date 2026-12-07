import Mathlib

/-!
# Discrete derivatives distinguish slopes from offsets and curvature

Sources / inspiration: MATHLIB.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.FiniteDifferences

noncomputable section

def first (f : ℤ → ℝ) (n : ℤ) := f (n+1)-f n
def second (f : ℤ → ℝ) (n : ℤ) := first f (n+1)-first f n
theorem offset_invariant (f : ℤ → ℝ) (c : ℝ) (n : ℤ) : first (fun t => f t+c) n=first f n := by unfold first; ring
theorem linear_second_zero (a b : ℝ) (n : ℤ) : second (fun t => a*(t:ℝ)+b) n=0 := by unfold second first; push_cast; ring
theorem quadratic_curvature (a b c : ℝ) (n : ℤ) : second (fun t => a*(t:ℝ)^2+b*(t:ℝ)+c) n=2*a := by unfold second first; push_cast; ring

end

end Knowledge.Mathematics.FiniteDifferences
