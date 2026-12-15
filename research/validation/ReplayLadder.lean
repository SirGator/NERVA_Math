import Research.Ladder.Masks

/-! LR-0080. One line per session and readout. First the width, then
six snapshots × four items × (clean, perturbed, gain, retention).
The transport layer sends all masks as unsigned decimal integers. -/

open Research.Ladder.Masks

private def checkRecord (line : String) : IO Unit := do
  let some (n :: values) := (line.trimAscii.toString.splitOn " ").mapM String.toNat? |
    throw (IO.userError "Malformed field")
  if (n != 256 && n != 4096) || values.length != 96 || values.any (· ≥ 2^n) then
    throw (IO.userError "Wrong width or number of masks")
  let data := values.toArray
  let get := fun (t i field : ℕ) => data[(t*4+i)*4+field]!
  let clean := fun t i => get t i 0
  let noisy := fun t i => get t i 1
  let pool := List.range 4
  for i in pool do
    let mut retained := 0
    for t in [:6] do
      let hit := stableMask pool (clean t) (noisy t) i
      let gained := if t == i+1 then clear hit (clean i i ||| noisy i i) else 0
      retained := if t == i+1 then gained else retained &&& hit
      if gained != get t i 2 || retained != get t i 3 then
        throw (IO.userError s!"Feature mismatch at step {t}, item {i}")

def main : IO Unit := do
  let stream ← IO.getStdin
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    try
      checkRecord line
    catch err =>
      throw (IO.userError s!"Record {count+1}, {err}")
    count := count + 1
  if count == 0 then throw (IO.userError "No LR-0080 records")
  IO.println s!"LR-0080 checked {count} histories, {count * 24} mask rows"
