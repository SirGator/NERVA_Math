import Research.Model.QuantityMemory

/-! Integer replay of the fixed binary branches and controlled interventions.
The labels, tokenizer, selected spans and scores are external inputs. -/
namespace ReplayQuantityMemory
open Research.QuantityMemory

def parse (row : String) : IO (List Int) := do
  let some ns := (row.splitOn " ").mapM String.toInt? | throw (IO.userError "numbers")
  return ns

def answers (file : String) (size : Nat) : IO Unit := do
  let lines ← IO.FS.lines file
  let mut count := 0
  let mut selected := 0
  let mut fixed := 0
  let mut best := 0
  let mut conflict := 0
  for i in [0:lines.size] do
    let j :: bits ← parse lines[i]! | throw (IO.userError "empty")
    unless j == i && bits.length > 0 && bits.length % 4 == 0 &&
        bits.all (fun a => a == 0 || a == 1) do throw (IO.userError "keys")
    let a := bits.toArray
    let mut b := 0
    let mut r := 0
    let mut n := 0
    for t in [0:a.size/4] do
      let x := a[4*t]!
      let y := a[4*t+1]!
      let hit := a[4*t+2]!
      unless hit == (if a[4*t+3]! == 0 then x else y) do throw (IO.userError "choice")
      selected := selected + hit
      count := count + 1
      if x == 1 && y == 1 then b := b+1
      if x == 1 && y == 0 then r := r+1
      if x == 0 && y == 1 then n := n+1
    fixed := fixed + shared b r n
    best := best + flexible b r n
    if r > 0 && n > 0 then conflict := conflict + 1
  unless count == size do throw (IO.userError "incomplete partition")
  IO.println s!"{size} {selected} {fixed} {best} {conflict}/{lines.size}"

def checkTrace (x : List Int) (row : List Int) : IO (List Int) := do
  let c :: rest := row | throw (IO.userError "intercept")
  let a := rest.take x.length
  let [y,z] := rest.drop x.length | throw (IO.userError "pair")
  unless a.all (fun k => k.natAbs ≤ 1) && expr c a x == y &&
      expr c a (edit 1 x) == z && z - y == code a do throw (IO.userError "trace")
  return c :: a

def pairs (file : String) : IO Unit := do
  let lines ← IO.FS.lines file
  unless lines.size == 768 do throw (IO.userError "grid")
  let mut stable := 0
  let mut identified := 0
  for i in [0:lines.size] do
    let j :: k :: row ← parse lines[i]! | throw (IO.userError "key")
    unless j == i && k == (if i/4%2 == 0 then 2 else 4) do throw (IO.userError "order")
    let n := k.toNat
    let x := row.take n
    let ref ← checkTrace x ((row.drop n).take (n+3))
    match row.drop (2*n+3) with
    | [0] => pure ()
    | 1 :: data =>
      let a ← checkTrace x data
      stable := stable + 1
      if a == ref then identified := identified+1
    | _ => throw (IO.userError "stability")
  IO.println s!"{lines.size} {stable} {identified}"

end ReplayQuantityMemory

def main (args : List String) : IO Unit := do
  let [dev,contrast,pairs] := args | throw (IO.userError "three trace files required")
  ReplayQuantityMemory.answers dev 9536
  ReplayQuantityMemory.answers contrast 947
  ReplayQuantityMemory.pairs pairs
