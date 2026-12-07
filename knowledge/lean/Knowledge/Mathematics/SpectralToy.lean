import Mathlib

/-!
# Two-mode stability and antisymmetric memory

Sources / inspiration: MATHLIB, BALANCEDMEM.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Mathematics.SpectralToy

def step (a b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (a*x.1+b*x.2,b*x.1+a*x.2)
theorem common_mode (a b : ℝ) (x : ℝ × ℝ) : (step a b x).1+(step a b x).2 = (a+b)*(x.1+x.2) := by unfold step; ring
theorem differential_mode (a b : ℝ) (x : ℝ × ℝ) : (step a b x).1-(step a b x).2 = (a-b)*(x.1-x.2) := by unfold step; ring
theorem differential_preserved (a b : ℝ) (x : ℝ × ℝ) (h : a-b=1) : (step a b x).1-(step a b x).2 = x.1-x.2 := by rw [differential_mode,h,one_mul]
theorem common_mode_erased (a b : ℝ) (x : ℝ × ℝ) (h : a+b=0) : (step a b x).1+(step a b x).2 = 0 := by rw [common_mode,h,zero_mul]
def StableSelectiveModesTarget (a b : ℝ) : Prop := |a+b| < 1 ∧ a-b=1
theorem example_modes : StableSelectiveModesTarget (1/2) (-1/2) := by norm_num [StableSelectiveModesTarget]

end Knowledge.Mathematics.SpectralToy
