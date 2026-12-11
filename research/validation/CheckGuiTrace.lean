import Research.Model.GuiNavigation

/-! Replay the seven-channel desktop decisions from the two raw CSV files. -/

open Research.GuiNavigation

private def channels : List (Action × String) :=
  [(.left, "left"), (.right, "right"), (.up, "up"), (.down, "down"),
   (.enter, "ret"), (.escape, "esc"), (.backspace, "backspace")]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the agent log directory")
  let dir : System.FilePath := path
  let trace := (← IO.FS.lines (dir / "trace.csv")).drop 1
  let motor := (← IO.FS.lines (dir / "motor-activity.csv")).drop 1
  unless !trace.isEmpty && motor.size == trace.size * channels.length do
    throw (IO.userError "missing decisions or incomplete seven-channel data")
  let mut pulses := 0
  for row in trace, step in [:trace.size] do
    let [id, _, _, total, _, key, _] := row.splitOn "," |
      throw (IO.userError s!"malformed trace row {step}")
    let mut counts := []
    let mut sum := 0
    for (action, name) in channels, i in [:channels.length] do
      let raw := motor[step * channels.length + i]!
      let [time, _, code, value] := raw.splitOn "," |
        throw (IO.userError s!"malformed motor row at {step}")
      unless time == toString step && code == name do
        throw (IO.userError s!"expected {name} at {step}")
      let some n := value.toNat? | throw (IO.userError s!"invalid count at {step}")
      counts := (action, n) :: counts
      sum := sum + n
    let spikes := fun a => (counts.lookup a).getD 0
    let expected := ((decode spikes 3 1).bind (fun a => channels.lookup a)).getD "none"
    unless id == toString step && sum == total.toNat?.getD (sum + 1) && expected == key do
      throw (IO.userError s!"mismatch at {step}, expected {sum} spikes and {expected}, got {row}")
    if key != "none" then pulses := pulses + 1
  IO.println s!"Matched {trace.size} decisions, {pulses} pulses, {trace.size - pulses} idle."
