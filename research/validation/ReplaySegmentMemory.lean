import Research.Model.SegmentMemory

/-! Each row uses fresh integer word identifiers. No text is required.
The replay starts at the parsed word sequences and whole-tree hit flags. -/
open Research.SegmentMemory

namespace ReplaySegmentMemory

def tokens (text : String) : IO (List ℕ) := do
  let some values := (text.splitOn ",").mapM String.toNat?
    | throw (IO.userError "invalid token")
  if values.isEmpty then throw (IO.userError "empty token sequence")
  return values

def verify (line : String) : IO (Nat × Nat × Nat × Nat) := do
  let a :: b :: x :: y :: source :: rest := line.splitOn "|"
    | throw (IO.userError "missing observations")
  unless [a,b,x,y].all (fun s => s == "0" || s == "1") do
    throw (IO.userError "expected bits")
  let xs ← tokens source
  let goals ← rest.mapM tokens
  let one := goals.all (fun value => decide (value <:+: xs))
  let many := accepts xs goals
  unless (a == "1") == one && (b == "1") == many do
    throw (IO.userError "inconsistent copy flags")
  if (x == "1" && !one) || (y == "1" && !many) then
    throw (IO.userError "impossible reported hit")
  return (one.toNat,many.toNat,(x == "1").toNat,(y == "1").toNat)

end ReplaySegmentMemory

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected file")
  let lines ← IO.FS.lines file
  if lines.isEmpty then throw (IO.userError "empty file")
  let mut single := 0
  let mut multi := 0
  let mut first := 0
  let mut second := 0
  for line in lines do
    let (a,b,x,y) ← ReplaySegmentMemory.verify line
    single := single + a
    multi := multi + b
    first := first + x
    second := second + y
  IO.println s!"{lines.size},{single},{multi},{first},{second}"
