import Token.Scaling.ModelSize

namespace NERVA.Token

/-- Full-precision AdamW parameter values, gradients and two moments,
assuming one FP32 array for each. -/
def fp32AdamWParameterBytes (parameters : ℕ) : ℕ :=
  4 * parameters + 4 * parameters + 4 * parameters + 4 * parameters

theorem fp32AdamWParameterBytes_eq (parameters : ℕ) :
    fp32AdamWParameterBytes parameters = 16 * parameters := by
  unfold fp32AdamWParameterBytes
  omega

/-- A necessary capacity condition when all four arrays are resident. -/
theorem fp32AdamWParameterBytes_le_iff (parameters capacity : ℕ) :
    fp32AdamWParameterBytes parameters ≤ capacity ↔ parameters ≤ capacity / 16 := by
  rw [fp32AdamWParameterBytes_eq]
  omega

example : 12 * 2 ^ 30 < fp32AdamWParameterBytes 1_000_000_000 := by decide

/-- Two FP32 fields for each candidate edge at every recorded backbone step.
`tokens` and `tapes` count the simultaneously retained positions and sequences. -/
def ModelSize.edgeTapeFieldsBytes (model : ModelSize) (tokens tapes : ℕ) : ℕ :=
  8 * model.backboneOps * tokens * tapes

/-- Segment replay bounds these two dense fields by reducing concurrently
recorded positions and tapes. Other stored state is outside the equation. -/
theorem ModelSize.edgeTapeFieldsBytes_replay_le (model : ModelSize)
    {context batch segment replayTapes : ℕ}
    (hsegment : segment ≤ context) (htapes : replayTapes ≤ batch) :
    model.edgeTapeFieldsBytes segment replayTapes ≤ model.edgeTapeFieldsBytes context batch := by
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hsegment) htapes

end NERVA.Token
