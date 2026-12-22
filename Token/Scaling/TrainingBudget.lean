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

/-- For a fixed number of simultaneously retained tapes, invert the budget
for the two dense edge fields. A zero per-token count leaves the segment
unconstrained by this particular budget. -/
theorem ModelSize.edgeTapeFieldsBytes_budget_iff (model : ModelSize)
    (segment tapes capacity : ℕ) :
    model.edgeTapeFieldsBytes segment tapes ≤ capacity ↔
      8 * model.backboneOps * tapes = 0 ∨
        segment ≤ capacity / (8 * model.backboneOps * tapes) := by
  let perToken := 8 * model.backboneOps * tapes
  have hcount : model.edgeTapeFieldsBytes segment tapes = segment * perToken := by
    unfold ModelSize.edgeTapeFieldsBytes perToken
    ac_rfl
  change _ ↔ perToken = 0 ∨ segment ≤ capacity / perToken
  rw [hcount]
  by_cases h : perToken = 0
  · simp [h]
  · simp [h, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]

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

/-- Block-mean key width for positive block size. The zero feature case
has no blocks, and the final nonempty block may be smaller than the others. -/
def associativeBlockKeys (features block : ℕ) : ℕ :=
  if features = 0 then 0 else (features - 1) / block + 1

/-- Bytes in the FP32 associative matrix of one session, excluding workspace
and any simultaneously retained snapshots. -/
def associativeMatrixBytes (features block : ℕ) : ℕ :=
  4 * features * associativeBlockKeys features block

theorem associativeBlockKeys_antitone (features : ℕ) {small large : ℕ}
    (hsmall : 0 < small) (hle : small ≤ large) :
    associativeBlockKeys features large ≤ associativeBlockKeys features small := by
  unfold associativeBlockKeys
  split
  · exact Nat.le_refl _
  · exact Nat.add_le_add_right (Nat.div_le_div_left hle hsmall) 1

theorem associativeMatrixBytes_block_le (features : ℕ) {small large : ℕ}
    (hsmall : 0 < small) (hle : small ≤ large) :
    associativeMatrixBytes features large ≤ associativeMatrixBytes features small :=
  Nat.mul_le_mul_left _ (associativeBlockKeys_antitone features hsmall hle)

example : associativeMatrixBytes 2413 16 = 1_457_452 := by decide
example : associativeMatrixBytes 2413 64 = 366_776 := by decide

end NERVA.Token
