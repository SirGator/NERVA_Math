import Mathlib

/-!
# Hebbian update on centered rates versus uncentered correlations

Sources / inspiration: MATHLIB, SPIKING-ICA, ADAPTIVE-CODE.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.Neurobiology.HebbianCenteredUpdate

noncomputable section

def update (η x y mx my : ℝ) := η*(x-mx)*(y-my)
theorem offset_invariant (η x y mx my a b : ℝ) : update η (x+a) (y+b) (mx+a) (my+b)=update η x y mx my := by unfold update; ring
theorem baseline_no_update (η x y : ℝ) : update η x y x y=0 := by simp [update]
theorem opposite_deviation_depression (η a b : ℝ) (hη : 0 < η) (ha : 0 < a) (hb : b<0) : update η a b 0 0<0 := by
  simp only [update,sub_zero]; exact mul_neg_of_pos_of_neg (mul_pos hη ha) hb
theorem two_sample_common_baseline (η a b mx my : ℝ) : update η (mx+a) (my+b) mx my+update η (mx-a) (my-b) mx my=2*η*a*b := by unfold update; ring

end

end Knowledge.Neurobiology.HebbianCenteredUpdate
