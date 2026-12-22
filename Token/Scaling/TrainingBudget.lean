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

/-- Candidate edge slots in a fixed-depth training run with one pruning event.
All updates use the same number of target tokens and internal steps. The removed
edges are present through the update at whose end they are removed. Routing,
backward passes, readout work and optimizer cost are outside this count. -/
def pruningTrainingEdgeSlots (retained removed updates before targets steps : ℕ) : ℕ :=
  (retained * updates + removed * before) * targets * steps

/-- Separate counting of the two graph sizes gives the same budget. -/
theorem pruningTrainingEdgeSlots_phases (retained removed before after targets steps : ℕ) :
    pruningTrainingEdgeSlots retained removed (before + after) before targets steps =
      ((retained + removed) * before + retained * after) * targets * steps := by
  unfold pruningTrainingEdgeSlots
  rw [Nat.mul_add retained, Nat.add_mul retained]
  ac_rfl

/-- Delaying pruning by a fixed number of updates adds exactly the slots
associated with the removed edges during those updates. The delayed event
must still fall within the total update count for the schedule interpretation. -/
theorem pruningTrainingEdgeSlots_delay (retained removed updates before delay targets steps : ℕ) :
    pruningTrainingEdgeSlots retained removed updates (before + delay) targets steps =
      pruningTrainingEdgeSlots retained removed updates before targets steps +
        removed * delay * targets * steps := by
  unfold pruningTrainingEdgeSlots
  rw [Nat.mul_add removed, ← Nat.add_assoc, Nat.add_mul, Nat.add_mul]

example : pruningTrainingEdgeSlots 115_800 115_800 32 16 96 2 =
    pruningTrainingEdgeSlots 115_800 115_800 32 1 96 2 + 333_504_000 := by decide

end NERVA.Token
