import Research.ActionChoice.BoundedRecovery

open Research.ActionChoice.BoundedRecovery

private def motor : String → Option (Option Key)
  | "a" => some (some .a)
  | "b" => some (some .b)
  | "wait" => some none
  | _ => none

private def effect : String → Option Bool
  | "0" => some false
  | "1" => some true
  | _ => none

/-- Each row contains the proposal, actual execution and native observation.
The effect is applied only once the predicted execution has been checked. -/
private def replayRow (s : State) (line : String) : Option (State × ℕ) := do
  let [suggestion, execution, observed] := line.splitOn " " | none
  let proposal ← motor suggestion
  let actual ← motor execution
  let seen ← effect observed
  let (expected, intermediate) := choose 4 s proposal
  if expected = actual then
    some (observe intermediate actual seen, overrideCost proposal actual)
  else
    none

def main : IO Unit := do
  let stream ← IO.getStdin
  let mut state := initial
  let mut count := 0
  let mut interventions := 0
  repeat
    let raw ← stream.getLine
    if raw.isEmpty then break
    count := count + 1
    let some (next, cost) := replayRow state raw.trimAscii.toString
      | throw (IO.userError s!"invalid or inconsistent decision at row {count}")
    state := next
    interventions := interventions + cost
  if count = 0 then
    throw (IO.userError "expected at least one decision")
  IO.println s!"{count} checked decisions, {interventions} interventions"
