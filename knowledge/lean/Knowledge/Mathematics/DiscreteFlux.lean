import Mathlib

/-!
# Conservative transfers and dissipative flux on two compartments

Sources / inspiration: MATHLIB, BENNA.
Draft v0.6: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.Mathematics.DiscreteFlux

def transfer (x y j : ℝ) : ℝ × ℝ := (x-j,y+j)
def total (s : ℝ × ℝ) : ℝ := s.1+s.2
theorem transfer_conserves (x y j : ℝ) : total (transfer x y j) = x+y := by unfold total transfer; ring
theorem positive_transfer_bounds (x y j : ℝ) (hx : j ≤ x) (hy : -y ≤ j) : 0 ≤ (transfer x y j).1 ∧ 0 ≤ (transfer x y j).2 := by unfold transfer; constructor <;> linarith
theorem diffusive_difference (x y k : ℝ) : (transfer x y (k*(x-y))).1 - (transfer x y (k*(x-y))).2 = (1-2*k)*(x-y) := by unfold transfer; ring
theorem leak_reduces_total (x y j leak : ℝ) (h : 0 < leak) : total (transfer (x-leak) y j) < x+y := by rw [transfer_conserves]; linarith
def ConservativeMemoryTarget (f : ℝ × ℝ → ℝ × ℝ) : Prop := ∀ s, total (f s) = total s

end Knowledge.Mathematics.DiscreteFlux
