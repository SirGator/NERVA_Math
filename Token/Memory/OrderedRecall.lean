import Token.Memory.Delta

namespace NERVA.Token

/-- Coordinate address used by the bounded ordered readout. -/
def orderedSlot {n : ℕ} (address : Fin n) : Fin n → ℝ :=
  fun i => if i = address then 1 else 0

theorem associationRead_orderedSlot {n : ℕ} (row : Fin n → ℝ) (address : Fin n) :
    associationRead row (orderedSlot address) = row address := by
  simp [associationRead, orderedSlot, mul_ite]

/-- At unit retention a delta write to a basis slot changes only that column.
The unit key has divisor two. -/
theorem associationDeltaWrite_orderedSlot {n : ℕ} (value : ℝ)
    (row : Fin n → ℝ) (address index : Fin n) :
    associationDeltaWrite 1 value row (orderedSlot address) index =
      if index = address then (row index + value) / 2 else row index := by
  simp only [associationDeltaWrite, associationWrite, associationDeltaDivisor,
    associationRead_orderedSlot, one_mul]
  by_cases same : index = address
  · simp [orderedSlot, same]
    ring
  · simp [orderedSlot, same]

/-- A schedule with at most one write per slot reads that value at half
amplitude from zero state. Unwritten addresses retain their initial values.
Read-only steps do not enter the list of writes. -/
theorem orderedSlot_fold_delta_recall {n : ℕ} (values : Fin n → ℝ)
    (schedule : List (Fin n)) (unique : schedule.Nodup) (initial : Fin n → ℝ)
    (query : Fin n) :
    let update := fun row i => associationDeltaWrite 1 (values i) row (orderedSlot i)
    associationRead (schedule.foldl update initial) (orderedSlot query) =
      if query ∈ schedule then (initial query + values query) / 2 else initial query := by
  dsimp only
  induction schedule generalizing initial with
  | nil => simp [associationRead_orderedSlot]
  | cons address rest ih =>
    obtain ⟨missing, restUnique⟩ := List.nodup_cons.mp unique
    rw [List.foldl_cons, ih restUnique, associationDeltaWrite_orderedSlot]
    by_cases same : query = address
    · subst query
      simp [missing]
    · simp [same]

end NERVA.Token
