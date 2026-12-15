import Research.Selectivity

/-! LR-0078. Each line contains a founder count, 22 ordered A/B probes
and eleven observed identity masks as unsigned decimal integers.
The companion Python script only handles transport and paired diagnostics. -/

open Research.AESM.GrowthEfficiency Research.Selectivity.ResponseHistory

private def decode (n mask : ℕ) : Cells :=
  (Finset.range n).filter (fun j => mask.testBit j)

private def results (s : Session) (bs : List Probe) : List Cells :=
  let anchor := newA s
  let clean := {s with dropout := s.interference}
  [anchor, newB s, robustA clean, robustB clean, robustA s, robustB s,
    firstSet shared anchor bs, firstSet quiet anchor bs, firstSet reversed anchor bs,
    recovered anchor bs.dropLast s.trainedB, survivors anchor bs]

private def checkRow (line : String) : IO Unit := do
  let some values := ((line.trimAscii.toString.splitOn " ").mapM String.toNat?) |
    throw (IO.userError "Invalid decimal field")
  let n :: masks := values | throw (IO.userError "Missing founder count")
  if n == 0 || n > 256 || masks.length != 55 || masks.any (· ≥ 2^n) then
    throw (IO.userError "Expected 55 masks within the founder range")
  let data := (masks.map (decode n)).toArray
  let atStage := fun i : ℕ => Probe.mk data[2*i]! data[2*i+1]!
  let bs := (List.range 16).map (fun i => atStage (3+i))
  let s : Session :=
    ⟨atStage 0, atStage 1, atStage 2, atStage 18, atStage 19, atStage 20, atStage 21⟩
  unless results s bs = data.toList.drop 44 do
    throw (IO.userError "A/B identity mismatch")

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
  if count == 0 then throw (IO.userError "No LR-0078 trajectories")
  IO.println s!"LR-0078 replay passed for {count} trajectories"
