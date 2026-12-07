import Mathlib

/-!
# Sequential learning with exact orthogonal protection

Sources / inspiration: MATHLIB, PLASTICITY.
Draft v0.7: original abstraction, not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.ArtificialIntelligence.OrthogonalUpdates

noncomputable section

def dot (x y : ℝ × ℝ) : ℝ := x.1*y.1+x.2*y.2
def update (w x : ℝ × ℝ) (η : ℝ) : ℝ × ℝ := (w.1+η*x.1,w.2+η*x.2)
theorem readout_change (w x y : ℝ × ℝ) (η : ℝ) : dot (update w x η) y-dot w y=η*dot x y := by unfold dot update; ring
theorem protected (w x y : ℝ × ℝ) (η : ℝ) (h : dot x y=0) : dot (update w x η) y=dot w y := by have hd := readout_change w x y η; rw [h,mul_zero] at hd; linarith
theorem update_commutes (w x y : ℝ × ℝ) (a b : ℝ) : update (update w x a) y b=update (update w y b) x a := by ext <;> simp [update] <;> ring
theorem self_gain (w x : ℝ × ℝ) (η : ℝ) (hη : 0≤η) : dot w x≤dot (update w x η) x := by have h := readout_change w x x η; unfold dot at h; nlinarith [mul_nonneg hη (sq_nonneg x.1),mul_nonneg hη (sq_nonneg x.2)]

end

end Knowledge.ArtificialIntelligence.OrthogonalUpdates
