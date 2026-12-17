import Research.ActionChoice.CameraEndpoint

open Research.ActionChoice.CameraEndpoint

-- Two earlier effective attempts agree. Their common next action differs.
example :
    replay 2 .right 0 1 = replay 3 .right 0 1 ∧
      replay 2 .right 0 2 = replay 3 .right 0 2 ∧
      replay 2 .right 0 3 = 2 ∧ replay 3 .right 0 3 = 3 := by
  decide

-- A faithful completed receipt identifies the endpoint without its prior value.
example {limit : ℕ} (inside : 3 ≤ limit)
    (receipt : (some 3 : Option ℕ) = some (advance limit .right 3)) : limit = 3 :=
  ((confirmed_limit id inside (by intro _; decide) receipt).mp rfl).symm

example : (none : Option ℕ) ≠ some (advance 3 .right 3) := by
  decide

-- A delivered observation can remain unchanged when the image aliases the move.
example :
    let view : ℕ → Unit := fun _ => ()
    some (view (advance 4 .right 3)) = some (view 3) ∧ advance 4 .right 3 ≠ 3 := by
  decide

-- Earlier lack of effect does not constrain a changed clamp at the same pose.
example : advance 3 .right 3 = 3 ∧ advance 4 .right 3 = 4 := by
  decide

example (count : ℕ) : (fun pose => advance 3 Move.right pose)^[count] 3 = 3 :=
  stable_noop (fun pose motor => advance 3 motor pose) 3 .right (by decide) count

-- The first alternative turn can retrace a visit. Two turns reach a new pose.
example :
    replay 4 .left 4 1 ∈ ({3, 4} : Finset ℕ) ∧
      replay 4 .left 4 2 ∉ ({3, 4} : Finset ℕ) := by
  decide
