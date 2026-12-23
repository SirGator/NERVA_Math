import Token.Memory.DeltaRead

namespace NERVA.Token

/-- Abstract dynamic memory coordinate, independent of fast computation. -/
def contextCoordinateUpdate (memory gate correction : ℝ) : ℝ :=
  memory + gate * correction

theorem contextCoordinateUpdate_closed (memory correction : ℝ) :
    contextCoordinateUpdate memory 0 correction = memory := by
  simp [contextCoordinateUpdate]

/-- Arbitrarily many computation steps with closed write gates preserve memory. -/
theorem contextClosedFold (corrections : List ℝ) (memory : ℝ) :
    corrections.foldl (fun m c => contextCoordinateUpdate m 0 c) memory = memory := by
  induction corrections generalizing memory with
  | nil => rfl
  | cons c rest ih => simp [List.foldl_cons, contextCoordinateUpdate_closed, ih]

/-- At unit retention, a closed gate preserves every read, regardless of key. -/
theorem contextClosedReadDifference {n : ℕ} (value : ℝ)
    (left right key query : Fin n → ℝ) (unit : associationRead key key = 1) :
    let write := fun row =>
      gatedDeltaWriteWithDivisor 0 1 value (max 1 (associationRead key key)) row key
    associationRead (write left) query - associationRead (write right) query =
      associationRead left query - associationRead right query := by
  rw [gatedNormalizedDeltaRead_unit_retention_difference 0 value left right key query unit]
  ring

/-- Orthogonal writes preserve a historical read difference at unit retention,
even when the write gate is open. -/
theorem contextOrthogonalReadDifference {n : ℕ} (gate value : ℝ)
    (left right key query : Fin n → ℝ) (unit : associationRead key key = 1)
    (orthogonal : associationRead key query = 0) :
    let write := fun row =>
      gatedDeltaWriteWithDivisor gate 1 value (max 1 (associationRead key key)) row key
    associationRead (write left) query - associationRead (write right) query =
      associationRead left query - associationRead right query := by
  rw [gatedNormalizedDeltaRead_unit_retention_difference gate value left right key query unit,
    orthogonal]
  ring

end NERVA.Token
