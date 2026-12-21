import Token.Composition.Fusion

namespace NERVA.Token

/-- Two-coordinate block mean in the real model. -/
noncomputable def pairMean (x y : ℝ) : ℝ := (x + y) / 2

/-- Averaging a reconstructed block preserves its encoded value. -/
theorem pairMean_repeat (z : ℝ) : pairMean z z = z := by
  unfold pairMean
  ring

/-- Perturbing coordinates in opposite directions loses the perturbation. -/
theorem pairMean_loses_difference (x y d : ℝ) :
    pairMean (x + d) (y - d) = pairMean x y := by
  unfold pairMean
  ring

/-- Two distinct input pairs can share the same compressed representation. -/
theorem pairMean_not_injective : ¬ Function.Injective (fun p : ℝ × ℝ => pairMean p.1 p.2) := by
  intro injective
  have sameMean : pairMean 1 (-1) = pairMean 0 0 := by norm_num [pairMean]
  have equal : ((1, -1) : ℝ × ℝ) = (0, 0) := injective sameMean
  have impossible := congrArg Prod.fst equal
  norm_num at impossible

end NERVA.Token
