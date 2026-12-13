import Research.Model.Regionalization

/-! Exact contrast and bilateral counts from 4 × 4 arrays of matched
differences. Each denominator is 16 trials × 4 controls. The grouping,
spike simulation and classification are outside this calculation. -/
namespace ReplayRegionalization
open Research.Regionalization

def parse (row : String) : IO (Array Int) := do
  let some nums := (row.splitOn " ").mapM String.toInt? | throw (IO.userError "numbers")
  return nums.toArray

def replay (file : String) : IO Unit := do
  let lines ← IO.FS.lines file
  unless lines.size == 160 do throw (IO.userError "grid")
  for mode in [0:4] do
    let mut total := 0
    let mut pairs := 0
    for start in [0:8] do
      for size in [0:5] do
        let a ← parse lines[mode*40+start*5+size]!
        unless a.size == 25 && a[0]! == mode && a[1]! == 24031 + start &&
            a[2]! == 1024 * (2 : Int)^size do throw (IO.userError "key")
        let m := fun (i j : Nat) => a[9+i*4+j]!
        let mut score := 0
        let mut crossedCount := 0
        for i in [0:4] do
          unless a[5+i]! == 0 || a[5+i]! == 1 do throw (IO.userError "presence")
          let mut other := 0
          for j in [0:4] do
            unless (m i j).natAbs ≤ 64 && (a[5+i]! == 1 || m i j == 0) do
              throw (IO.userError "counts")
            if i != j then other := other + m i j
            if i < j && m i j < m i i && m j i < m j j then
              crossedCount := crossedCount + 1
          score := score + contrast (m i i) 0 other 0
        unless score == a[3]! && crossedCount == a[4]! do throw (IO.userError "score")
        total := total + score
        pairs := pairs + crossedCount
    IO.println s!"{mode} {total}/30720 {pairs}/240"

end ReplayRegionalization

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "matrix file")
  ReplayRegionalization.replay file
