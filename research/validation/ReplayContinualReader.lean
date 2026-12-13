import Research.Model.ContinualReader

/-! Recount order-independent German/English pairs from per-utterance
equality classes. Column 0 is the target, followed by the nine readouts.
The protected subset and the equivalence classes are supplied externally.
This is executable validation, not a proof of the floating point learner. -/
namespace ReplayContinualReader

structure Item where
  safe : Bool
  values : Array Nat
  deriving Inhabited

def parse (row : String) : IO (Nat × Nat × Item) := do
  let some (l :: n :: p :: rest) := (row.splitOn " ").mapM String.toNat?
    | throw (IO.userError "bad data")
  unless l < 2 && p < 2 && rest.length == 10 && rest.all (· < 10) do
    throw (IO.userError "bad record")
  let a := rest.toArray
  -- 1 original, 2 expanded, 3 other, 4 direct, 5 uniform,
  -- 6 local, 7 locked, 8 direct with replay, 9 local with replay.
  if p == 1 && (a[1]! != a[2]! || a[1]! != a[7]!) then
    throw (IO.userError "protected answer changed")
  return (l, n, ⟨p == 1, a⟩)

def hit (x : Item) (k : Nat) := x.values[0]! == x.values[k]!

def summary (l k : Nat) (rows : Array Item) : IO Unit := do
  let mut good := 0
  let mut lost := 0
  let mut won := 0
  let mut changed := 0
  let mut safe := 0
  let mut changedSafe := 0
  for x in rows do
    if hit x k then good := good + 1
    if hit x 1 && !hit x k then lost := lost + 1
    if !hit x 1 && hit x k then won := won + 1
    if x.safe then safe := safe + 1
    if x.values[1]! != x.values[k]! then
      changed := changed + 1
      if x.safe then changedSafe := changedSafe + 1
  IO.println s!"{l},{k},{rows.size},{good},{lost},{won},{changed},{safe},{changedSafe}"

def verify (file : String) : IO Unit := do
  let lines ← IO.FS.lines file
  unless lines.size == 7935 do throw (IO.userError "missing observations")
  let mut de := Array.replicate 3549 (default : Item)
  let mut en := Array.replicate 4386 (default : Item)
  for line in lines do
    let (l, n, x) ← parse line
    if l == 0 then
      unless n < de.size && de[n]!.values.isEmpty do
        throw (IO.userError "bad German key")
      de := de.set! n x
    else
      unless n < en.size && en[n]!.values.isEmpty do
        throw (IO.userError "bad English key")
      en := en.set! n x
  for k in [1:10] do
    summary 0 k de
    summary 1 k en
    let mut both := 0
    for i in [0:de.size] do
      if hit de[i]! k && hit en[i]! k then both := both + 1
    IO.println s!"2,{k},{de.size},{both}"

end ReplayContinualReader

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one data file")
  ReplayContinualReader.verify file
