import Research.ActionChoice.DirectedReturn

open Research.ActionChoice.DirectedReturn

-- Physical endpoint changes in the dropped coordinate are invisible.
example :
    -delta Prod.fst ((0, 0) : ℤ × ℤ) (1, 0) = delta Prod.fst ((1, 0) : ℤ × ℤ) (0, 1) ∧
      ((0, 1) : ℤ × ℤ) ≠ (0, 0) := projected_return_collision

-- An identical signed inverse with different middle endpoints need not return.
example : -delta id (0 : ℤ) 1 = delta id 2 1 ∧ (1 : ℤ) ≠ 0 := by norm_num [delta]

-- Opposite signs alone discard the magnitude needed for the test.
example : 0 < delta id (0 : ℤ) 2 ∧ delta id (2 : ℤ) 1 < 0 ∧
    -delta id (0 : ℤ) 2 ≠ delta id 2 1 := by norm_num [delta]

-- Avoiding the immediate inverse around a three-state cycle still revisits the first state.
example : -delta id (0 : ℤ) 1 ≠ delta id 1 2 ∧
    -delta id (1 : ℤ) 2 ≠ delta id 2 0 ∧ (0 : ℤ) ∈ [0, 1, 2] := by norm_num [delta]

-- Both switches are available. With the return excluded, only waiting remains.
private def destination (wait : Bool) : ℤ := if wait then 1 else 0

example {a : Bool} (nonreturn : -delta id (0 : ℤ) 1 ≠ delta id 1 (destination a)) :
    a = true := by
  have arrival := only_wait_without_alternative id Function.injective_id (0 : ℤ) 1 destination
    (by intro choice; cases choice <;> simp [destination]) nonreturn
  cases a <;> norm_num [destination] at *
