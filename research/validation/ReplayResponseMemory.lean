import Research.Model.ResponseMemory

/-!
Independent integer check of the stored choices. Scale binary32 by 2^149.
The reference trace decays by 15/16. Fold the entire difference between the
stored final score and this ideal inhibition into the effective drive.
Check the bounds of response_nine, including at ties. The exporter is trusted
for parsing floats and connecting identical structures to test rows.
-/
namespace ReplayResponseMemory

def scale : Int := 2 ^ 149

def verify (file : String) : IO Unit := do
  let lines ← IO.FS.lines file
  unless lines.size == 2948 do throw (IO.userError "incomplete test")
  for mode in [0:2] do
    let mut tasks := 0
    let mut turns := 0
    let mut checks := 0
    let mut maxDiff := 0
    for j in [0:1474] do
      let line := lines[mode * 1474 + j]!
      let some (m :: i :: count :: sz :: row) := (line.splitOn " ").mapM String.toInt?
        | throw (IO.userError "bad numbers")
      unless m == mode && i == j && count > 0 && sz ≥ 0 && sz ≤ 9 do
        throw (IO.userError "unknown case or size")
      tasks := tasks + count
      let n := sz.toNat
      let a := row.toArray
      unless a.size == n * (2 + 3*n) do throw (IO.userError "bad width")
      let mut ideal := Array.replicate n (0 : Int)
      for t in [0:n] do
        let p := t * (2 + 3*n)
        let y := a[p]!
        unless 0 ≤ y && y < sz && y == a[p+1]! && ideal[y.toNat]! == 0 do
          throw (IO.userError "repeat or mask disagreement")
        let mut winner := 0
        let mut high := -(scale*4)
        for k in [0:n] do
          let b := a[p + 2 + 3*k]!
          let trace := a[p + 3 + 3*k]!
          let value := a[p + 4 + 3*k]!
          unless 0 ≤ b && b ≤ scale && 0 ≤ trace && trace ≤ scale &&
              (trace == 0) == (ideal[k]! == 0) &&
              (value - b + 2*trace).natAbs * 1000000 ≤ scale do
            throw (IO.userError "invalid raw score")
          let effective := value + 2 * ideal[k]!
          unless -9 * scale ≤ 100 * effective && 100 * effective ≤ 109 * scale do
            throw (IO.userError "effective drive outside the theorem")
          maxDiff := max maxDiff (effective - b).natAbs
          if value > high then
            winner := k
            high := value
          let step := (ideal[k]! + if k == y then scale else 0) * 15
          unless step % 16 == 0 do throw (IO.userError "loss of precision")
          ideal := ideal.set! k (step / 16)
          checks := checks + 1
        unless winner == y do throw (IO.userError "winner or tie rule")
        turns := turns + 1
      unless ideal.all (· > 0) do throw (IO.userError "omission")
    unless tasks == 12626 && turns == 3001 && checks == 8021 do
      throw (IO.userError "wrong totals")
    let ppm := (maxDiff * 1000000 + scale.toNat - 1) / scale.toNat
    IO.println s!"{mode},{tasks},{turns},{checks},{ppm}"

end ReplayResponseMemory

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one data file")
  ReplayResponseMemory.verify file
