import Token.Composition.Compression

namespace NERVA.Token

/-- Keeping the larger of two coordinates in absolute value leaves the
smaller squared reconstruction error when the other coordinate is zeroed. -/
theorem magnitude_selection_exchange (kept discarded : ℝ)
    (h : |discarded| ≤ |kept|) : discarded ^ 2 ≤ kept ^ 2 := by
  have product := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (abs_nonneg kept) (abs_nonneg discarded))
  nlinarith [sq_abs kept, sq_abs discarded]

end NERVA.Token
