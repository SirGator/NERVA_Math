import Research.Model.GuiScaling

/-! Five-level pilot at 16×16, eight seeds, eight probes per seed.
Each row contains observed counts of reached goals for increasing sizes.
These checks are conditional on the supplied counts, not a population test. -/

open Research.GuiScaling

private def score64 (hits : List Nat) (i : Fin 5) : Score :=
  ⟨min 10000 (hits[i.val]?.getD 0 * 10000 / 64), by omega⟩

private def HasJump (hits : List Nat) : Prop :=
  ∃ start boundary, PlateauThenJump (score64 hits) 300 1500 start boundary

private theorem insufficient_gain (hits : List Nat)
    (low : (score64 hits 3).val < (score64 hits 2).val + 1500) :
    ¬ HasJump hits := by
  rintro ⟨start, boundary, _, plateau, room, _, jump⟩
  have fixed : boundary = 2 := Fin.ext (by change boundary.val = 2; omega)
  subst boundary
  exact Nat.not_le_of_lt low (jump 3 (by decide))

-- Active, local visual projections. Training lengths 0, 4, 16, 64, 256.
example : ¬ HasJump [35, 31, 11, 7, 11] := insufficient_gain _ (by decide)
example : ¬ HasJump [35, 27, 13, 7, 9] := insufficient_gain _ (by decide)
example : ¬ HasJump [29, 17, 5, 3, 5] := insufficient_gain _ (by decide)
example : ¬ HasJump [22, 14, 3, 2, 2] := insufficient_gain _ (by decide)
example : ¬ HasJump [14, 9, 2, 2, 4] := insufficient_gain _ (by decide)

-- Same experiment with the balanced visual projection.
example : ¬ HasJump [44, 22, 6, 2, 0] := insufficient_gain _ (by decide)
example : ¬ HasJump [34, 11, 6, 1, 0] := insufficient_gain _ (by decide)
example : ¬ HasJump [20, 8, 6, 0, 0] := insufficient_gain _ (by decide)
example : ¬ HasJump [18, 4, 2, 0, 0] := insufficient_gain _ (by decide)
example : ¬ HasJump [18, 1, 2, 0, 0] := insufficient_gain _ (by decide)
