import Research.Regulation.MaskReadout
import Research.Regulation.Sequence

/-! LR-0079. One decimal row per pair. The last two integers are the
exact numerator and denominator of the printed decimal. The empirical
table may round the rational value to within 10⁻¹². -/

open Research.Regulation.MaskReadout Research.Regulation.Sequence
open Research.AESM.GrowthEfficiency Research.Selectivity.ResponseHistory

/-- Seven or ten pairs followed by eight or twelve identity masks.
The optional C contrast is kept separate from the final A/B pair. -/
private def checkSession (n : ℕ) (masks : List ℕ) : IO Unit := do
  let extra := masks.length == 32
  if n == 0 || n > 512 || (!extra && masks.length != 22) || masks.any (· ≥ 2^n) then
    throw (IO.userError "Malformed identity record")
  let data := (masks.map (decode n)).toArray
  let atStage := fun i : ℕ => Probe.mk data[2*i]! data[2*i+1]!
  let s : Session :=
    ⟨atStage 0, atStage 1, atStage 2, atStage 3, atStage 4, atStage 5, atStage 6⟩
  let clean := {s with dropout := s.interference}
  let basic := [newA s, newB s, robustA clean, robustA s, robustB clean, robustB s,
    shared (newA s) s.trainedB, quiet (newA s) s.trainedB]
  let full := if extra then
      let c := newC (atStage 7) (atStage 8)
      let a := afterA s (atStage 9)
      let b := afterB s (atStage 9)
      basic ++ [c,a,b,c \ (a ∪ b)]
    else basic
  unless full = data.toList.drop (if extra then 20 else 14) do
    throw (IO.userError "Identity mismatch")

private def checkProbe (values : List ℕ) : IO Unit := do
  let [n, ports, excluded, a, b, joint, support, diff, live, top, bottom] := values |
    throw (IO.userError "Expected eleven natural numbers")
  if n == 0 || n > 512 || (a ||| b ||| excluded) ≥ 2^n then
    throw (IO.userError "Cell ID outside the population")
  if pop excluded n != ports || ((a ||| b) &&& excluded) != 0 then
    throw (IO.userError "Input port mismatch")
  if pop (a &&& b) n != joint || pop (a ||| b) n != support ||
     diff + joint != support || support + ports > n then
    throw (IO.userError "Response cardinalities disagree")
  if live != (decide (ready n a b)).toNat then
    throw (IO.userError "Activity mismatch")
  if bottom == 0 || top > bottom || |(top:ℚ)/bottom - score n a b| > 1/1000000000000 then
    throw (IO.userError "Effective separation mismatch")

def main : IO Unit := do
  let input ← IO.getStdin
  let mut count := 0
  let mut sessions := 0
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    try
      let some (n :: data) := (row.trimAscii.toString.splitOn " ").mapM String.toNat? |
        throw (IO.userError "Invalid decimal field")
      if data.length == 10 then
        checkProbe (n :: data)
        count := count + 1
      else
        checkSession n data
        sessions := sessions + 1
    catch err =>
      throw (IO.userError s!"Row {count+sessions+1}, {err}")
  if count == 0 then throw (IO.userError "No LR-0079 probes")
  IO.println s!"LR-0079 replay passed for {count} response pairs and {sessions} identity records"
