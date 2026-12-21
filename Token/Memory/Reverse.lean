import Token.Memory.Diagonal

namespace NERVA.Token

/-- Scalar state cotangent through a diagonal memory step. The output
cotangent and the future state cotangent meet at the same updated state. -/
def memoryReverse (retention outputCotangent futureCotangent : ℝ) : ℝ :=
  retention * (outputCotangent + futureCotangent)

/-- Backpropagating two segments with the boundary cotangent preserved
equals backpropagating their concatenation. -/
theorem memoryReverse_append (r terminal : ℝ) (earlier later : List ℝ) :
    (earlier ++ later).foldr (memoryReverse r) terminal =
      earlier.foldr (memoryReverse r) (later.foldr (memoryReverse r) terminal) := by
  simp only [List.foldr_append]

/-- With no intermediate readout seeds, a terminal gradient is weighted
by one factor of the retention for each step. -/
theorem memoryReverse_terminal (r terminal : ℝ) (steps : ℕ) :
    (List.replicate steps (0 : ℝ)).foldr (memoryReverse r) terminal =
      r ^ steps * terminal := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    simp only [List.replicate_succ, List.foldr_cons, ih, memoryReverse, zero_add, pow_succ]
    ring

end NERVA.Token
