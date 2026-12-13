import Research.Model.EventMemory

/-!
Independent integer evaluation of the pair and triple instances of
robust_matching. Binary32 currents were lifted to integers in units of 2⁻¹⁴⁹
by the exporter. We trust the mapping of texts to currents and the flag for
unrestricted span search. Only the fixed candidate tables are rescored here.
-/
namespace ReplayEventMemory

def scale : Int := 2 ^ 149

def losses (a : Array Int) : Int × Option Int :=
  if a.size == 4 then (a[0]! + a[3]! - a[1]! - a[2]!, none)
  else
    let x := a[0]! + a[4]! - a[1]! - a[3]!
    let y := a[0]! + a[8]! - a[2]! - a[6]!
    let z := a[4]! + a[8]! - a[5]! - a[7]!
    let base := a[0]! + a[4]! + a[8]!
    let cycle := max (a[1]! + a[5]! + a[6]!) (a[2]! + a[3]! + a[7]!)
    (min x (min y z), some (base - cycle))

def safe (swap : Int) (cycle : Option Int) (k : Int) : Bool :=
  100*swap > 4*k*scale && cycle.all (fun d => decide (100*d > 6*k*scale))

def checkRows (file part : String) (pairs triples : Nat) : IO Unit := do
  let lines ← IO.FS.lines file
  unless lines.size == 2*(pairs + triples) do throw (IO.userError "incomplete test")
  for mode in [0:2] do
    for n in [2:4] do
      let start := if n == 2 then 0 else pairs
      let count := if n == 2 then pairs else triples
      let mut sums := Array.replicate 10 0
      for i in [start:start+count] do
        let line := lines[2*i+mode]!
        let some (ix :: m :: size :: free :: values) := (line.splitOn " ").mapM String.toInt?
          | throw (IO.userError "bad numbers")
        unless ix == i && m == mode && size == n && (free == 0 || free == 1) &&
            values.length == n*n do throw (IO.userError "bad case or size")
        let (swap, cycle) := losses values.toArray
        let d := min swap (cycle.getD swap)
        let flags : Array Bool := #[decide (d > 0), d == 0, decide (d < 0), free == 1,
          decide (swap > 0), swap > 0 && d == 0, swap > 0 && d < 0,
          safe swap cycle 1, safe swap cycle 5, safe swap cycle 10]
        for j in [0:flags.size] do
          if flags[j]! then sums := sums.modify j (· + 1)
      let name := if mode == 0 then "auto" else "given"
      let csv := String.intercalate "," (sums.toList.map toString)
      IO.println s!"{part},{name},{n},{count},{csv}"

end ReplayEventMemory

def main (args : List String) : IO Unit := do
  let [file, part] := args | throw (IO.userError "expected scores.txt and test or gs")
  match part with
  | "test" => ReplayEventMemory.checkRows file part 13689 4036
  | "gs" => ReplayEventMemory.checkRows file part 1983 1094
  | _ => throw (IO.userError "unknown split")
