import Research.Model.RoleFeedback

/-! Replay quantized observations recorded by the independent Rust/Python
experiment. The input has no utterances or model weights. Each row gives
the two proposed answers' correctness, not a proof of their labels. -/
open Research.RoleFeedback

namespace ReplayRoleFeedback

structure Row where
  early : Int
  late : Int
  other : Int
  first : Bool
  second : Bool

def parse (g h : Int) (line : String) : IO Row := do
  let some [a,b,c,x,y,u,v,s,t] := (line.splitOn ",").mapM String.toInt?
    | throw (IO.userError "expected nine signed integers")
  unless 0 ≤ a && a ≤ 65535 && b.natAbs ≤ 65535 && c.natAbs ≤ 65535 &&
      [x,y,u,v,s,t].all (fun n => n == 0 || n == 1) && x+y ≤ 1 do
    throw (IO.userError "invalid potential or nonexclusive label")
  let row : Row := ⟨a,b,c,x == 1,y == 1⟩
  let one := fire g h a b
  let two := fire g h a c
  let exact := hit h ⟨g*b-8*a,row.first,row.second⟩
  let safe := hit h ⟨g*min b c-8*a,row.first,row.second⟩
  unless one == (u == 1) && two == (v == 1) && exact == (s == 1) && safe == (t == 1) do
    throw (IO.userError "inconsistent feedback")
  return row

def trial (g : Int) (r : Row) : Trial := ⟨g*r.late-8*r.early,r.first,r.second⟩

def replay (path : String) (g h : Int) : IO Unit := do
  unless 0 ≤ g && g ≤ 32 && 0 ≤ h && h ≤ 65535 do
    throw (IO.userError "invalid setting")
  let lines ← IO.FS.lines path
  if lines.isEmpty then throw (IO.userError "no data")
  let mut rows := #[]
  for line in lines do
    rows := rows.push (← parse g h line)
  let data := rows.toList
  let ts := data.map (trial g)
  let cycles := (data.filter fun r => fire g h r.early r.late && !fire g h r.early r.other).length
  let safe := data.map fun r => Trial.mk (g*min r.late r.other-8*r.early) r.first r.second
  IO.println s!"summary,{ts.length},{count ts Trial.first},{count ts Trial.second},{count ts (hit h)},{count ts (won h)},{count ts (lost h)},{cycles},{count safe (hit h)}"
  for gain in List.range 33 do
    let atGain := data.map (trial gain)
    let guard := protect atGain
    IO.println s!"guard,{gain},{guard},{count atGain (won guard)},{count atGain (lost guard)}"

end ReplayRoleFeedback

def main (args : List String) : IO Unit := do
  let [path,g,h] := args | throw (IO.userError "expected path gain hold")
  let some gain := g.toInt? | throw (IO.userError "invalid gain")
  let some hold := h.toInt? | throw (IO.userError "invalid hold")
  ReplayRoleFeedback.replay path gain hold
