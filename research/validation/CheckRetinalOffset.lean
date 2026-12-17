import Research.Perception.RetinalOffset

open Research.Perception.RetinalOffset

private def point (marked : ℤ) : Frame ℤ Unit Bool :=
  fun x _ => some (decide (x = marked))

private def window (last : ℤ) (x : ℤ) : Bool := decide (0 ≤ x ∧ x ≤ last)

private def single : Finset (ℤ × Unit) := {(0, ())}

-- A common image translation inside the field leaves the score intact.
example : score single (crop (window 3) (point 0)) (crop (window 3) (point 1)) 0 1 = 1 ∧
    score single (crop (window 3) (shiftFrame 1 (point 0)))
      (crop (window 3) (shiftFrame 1 (point 1))) 1 1 = 1 := by
  decide

-- After that same translation the target can be lost at a closer boundary.
example : score single (crop (window 1) (point 0)) (crop (window 1) (point 1)) 0 1 = 1 ∧
    score single (crop (window 1) (shiftFrame 1 (point 0)))
      (crop (window 1) (shiftFrame 1 (point 1))) 1 1 = 0 := by
  decide

-- Independent shifts of the before/after inputs require a new candidate offset.
example : score single (shiftFrame 2 (point 0)) (shiftFrame 3 (point 1)) 2 2 = 1 ∧
    score single (shiftFrame 2 (point 0)) (shiftFrame 3 (point 1)) 2 1 = 0 := by
  decide

example : score single (fun _ _ => (none : Option Bool)) (fun _ _ => none) 0 0 = 0 := by
  decide

-- The two even offsets fit the whole cyclic stripe. An odd offset does not.
example :
    let stripe : Frame (ZMod 4) Unit Bool := fun x _ => some (x.val % 2 == 0)
    score Finset.univ stripe stripe 0 0 = 4 ∧
      score Finset.univ stripe stripe 0 2 = 4 ∧ score Finset.univ stripe stripe 0 1 = 0 := by
  decide

-- Distinct observed patches can still tie on a partial match count.
example :
    let bank : Finset (ℤ × Unit) := {(0, ()), (1, ())}
    let source : Frame ℤ Unit Bool := fun _ _ => some true
    let stripe : Frame ℤ Unit Bool := fun x _ => some (decide (x % 2 = 0))
    sample stripe 0 (0, ()) ≠ sample stripe 1 (0, ()) ∧
      score bank source stripe 0 0 = 1 ∧ score bank source stripe 0 1 = 1 := by
  decide

-- The finite crop collision keeps both observations available inside the crop.
example : crop (window 1) (shiftFrame 1 (point 1)) 0 () = some false ∧
    crop (window 1) (shiftFrame 2 (point 1)) 1 () = some false := by
  decide

-- Present carriers support one orientation. A frame repeated in time supports neither.
example :
    let carrier : ℤ → Frame ℤ Unit Unit := fun marked x _ => if x = marked then some () else none
    direction (carrier 0) (carrier 1) 0 1 (0, ()) = (true, false) ∧
      direction (carrier 1) (carrier 0) 0 1 (0, ()) = (false, true) ∧
      direction (carrier 0) (carrier 0) 0 1 (0, ()) = (false, false) := by
  decide
