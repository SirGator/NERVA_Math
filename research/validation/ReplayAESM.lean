import Research.AESM.GrowthEfficiency

/-! LR-0077. Read the masks of the 14 independent probes for each session
and recompute the identity intersections using the Lean definitions.
The companion script performs CSV decoding and ledger checks only. -/

open Research.AESM.GrowthEfficiency

private def cells (n mask : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => mask.testBit j)

private def checkRow (line : String) : IO Unit := do
  let some values := ((line.trimAscii.toString.splitOn " ").mapM String.toNat?) |
    throw (IO.userError "Invalid decimal field")
  let n :: counts :: masks := values | throw (IO.userError "Missing header")
  if n == 0 || n > 256 || masks.any (· ≥ 2^n) then
    throw (IO.userError "Cell ID outside the LR-0077 founder range")
  let [xa,xb,ya,yb,pa,pb,za,zb,qa,qb,ia,ib,da,db,a,b,ra,rb] := masks.map (cells n) |
    throw (IO.userError "Expected fourteen input masks and four identity sets")
  let s : Session :=
    ⟨⟨xa,xb⟩,⟨ya,yb⟩,⟨pa,pb⟩,⟨za,zb⟩,⟨qa,qb⟩,⟨ia,ib⟩,⟨da,db⟩⟩
  unless newA s = a ∧ newB s = b ∧ robustA s = ra ∧ robustB s = rb ∧ pairs s = counts do
    throw (IO.userError "Identity or pair count mismatch")

def main : IO Unit := do
  let input ← IO.getStdin
  let mut count := 0
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    try
      checkRow row
    catch err =>
      throw (IO.userError s!"Row {count+1}, {err}")
    count := count + 1
  if count == 0 then throw (IO.userError "Empty AESM dataset")
  IO.println s!"AESM replay passed for {count} rows"
