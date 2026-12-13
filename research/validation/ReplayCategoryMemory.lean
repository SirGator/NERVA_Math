import Research.Model.CategoryMemory

/-! Replay from discrete feature addresses, word masses and seed indices.
No role annotations, source words or floating point readings are needed. -/
namespace ReplayCategoryMemory
open Research.CategoryMemory

structure Profile where
  mass : Nat
  cues : Array Nat
  deriving Inhabited

structure Pool where
  count : Nat
  cells : Array Nat
  norms : Array Nat

def numbers (s : String) : IO (List Nat) := do
  let some values := (s.splitOn " ").mapM String.toNat?
    | throw (IO.userError "bad number")
  return values

def profile (width : Nat) (s : String) : IO Profile := do
  let m :: cues ← numbers s | throw (IO.userError "missing profile")
  unless 1 ≤ m && m ≤ 10 && !cues.isEmpty && cues.length ≤ 128 &&
      cues.all (· < width) && cues.Pairwise (· < ·) do
    throw (IO.userError "invalid profile")
  return ⟨m,cues.toArray⟩

def pool (k width : Nat) (ps : Array Profile) (labels : Array Nat) : Pool := Id.run do
  let mut cells := Array.replicate (k * width) 0
  let mut norms := Array.replicate k 0
  for p in ps, j in labels do
    let mut norm := norms[j]!
    for f in p.cues do
      let i := k*f + j
      let x := cells[i]!
      let y := x + p.mass
      norm := norm + y*y - x*x
      cells := cells.set! i y
    norms := norms.set! j norm
  return ⟨k,cells,norms⟩

def predict (state : Pool) (options : List Nat) (p : Profile) (old : Nat) : Nat := Id.run do
  let k := state.count
  let mut hits := Array.replicate k 0
  for f in p.cues do
    let start := f*k
    for j in [0:k] do
      let amount := state.cells[start+j]!
      if amount > 0 then hits := hits.modify j (· + amount)
  let currents := hits
  return scan (fun j => ⟨currents[j]!,state.norms[j]!⟩) old options

def verify (file : String) : IO Unit := do
  let rows ← IO.FS.lines file
  let some first := rows[0]? | throw (IO.userError "empty file")
  let [width,k,n,t] ← numbers first | throw (IO.userError "bad dimensions")
  unless 0 < width && width ≤ 200000 && 1 < k && k ≤ 160 && k ≤ n &&
      n ≤ 10000 && 0 < t && t ≤ 145 && rows.size == n+t+2 do
    throw (IO.userError "wrong size")
  let ps ← (rows.extract 1 (n+1)).mapM (profile width)
  let seeds ← numbers rows[n+1]!
  unless seeds.length == k && seeds.all (· < n) && seeds.Nodup do
    throw (IO.userError "invalid seeds")
  let options := List.range k
  let mut state := pool k width (seeds.toArray.map (ps[·]!)) options.toArray
  let mut prev := Array.replicate n 0
  let mut changes := 0
  for round in [0:t+1] do
    let expected ← if round == t then pure prev else do
      let a ← numbers rows[n+2+round]!
      unless a.length == n && a.all (· < k) do throw (IO.userError "invalid labels")
      pure a.toArray
    let mut moved := 0
    for i in [0:n] do
      let got := predict state options ps[i]! prev[i]!
      if got != expected[i]! then
        throw (IO.userError s!"unexpected assignment {round} {i}")
      if got != prev[i]! then moved := moved + 1
    if round > 0 && round < t then
      if moved == 0 then throw (IO.userError "extra round")
      changes := changes + moved
    if round < t then
      state := pool k width ps expected
      prev := expected
  IO.println s!"{n},{k},{t-1},{changes}"

end ReplayCategoryMemory

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "profile file expected")
  ReplayCategoryMemory.verify file
