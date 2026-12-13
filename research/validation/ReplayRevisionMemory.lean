import Research.Model.RevisionMemory

/-!
Independent integer replay for fixed candidate tables. The exporter supplies
binary32 potentials scaled by 2^149, candidate order and correctness masks.
This checker derives decisions, the optimal nonnegative revision thresholds,
robustness for e = 1/20, the loss-free repair limit and the acceptance quotas.
-/
namespace ReplayRevisionMemory

def scale : Int := 2^149

structure Example where
  gap : Int
  repair : Bool
  harm : Bool
  deriving Inhabited

def readLine (line : String) : IO (List Int) := do
  let some values := (line.splitOn " ").mapM String.toInt? | throw (IO.userError "bad numbers")
  return values

def verifyCut (rows : Array Example) (cut : Int) : IO Unit := do
  -- Start with the first choice on all cases, lowering the threshold in blocks.
  let a := rows.qsort (fun x y => x.gap > y.gap)
  let mut best : Int := 0
  let mut threshold := a[0]!.gap
  let mut balance : Int := 0
  for i in [0:a.size] do
    let x := a[i]!
    if x.gap == 0 then break
    if x.repair then balance := balance + 1
    if x.harm then balance := balance - 1
    let next := if i+1 == a.size then 0 else a[i+1]!.gap
    if next < x.gap && best < balance then
      threshold := next
      best := balance
  unless threshold == cut do throw (IO.userError "non-optimal threshold or tie order")

def verifyGroup (lines : Array String) (start n : Nat) (cut : Int)
    (cal : Bool) : IO (List Nat) := do
  let mut hits := 0
  let mut moved := 0
  let mut won := 0
  let mut lost := 0
  let mut safe := 0
  let mut guardValue : Int := 0
  let mut rows : Array Example := #[]
  for i in [0:n] do
    let ix :: pos :: mask :: chosen :: entries ← readLine lines[start+i]!
      | throw (IO.userError "short record")
    let a := entries.toArray
    unless ix == i && (pos == 0 || pos == 1) && (pos == 1 || mask == 0) &&
        0 ≤ mask && mask < 2 ^ a.size && 0 < a.size && a.size ≤ 8 do
      throw (IO.userError "unexpected case or mask")
    let mut best := 0
    for j in [1:a.size] do
      if a[best]! < a[j]! then best := j
    let gap := a[best]! - a[0]!
    let pick := if cut < gap then best else 0
    unless chosen == pick do throw (IO.userError "selection differs")
    let ok := fun j : Nat => mask.toNat.testBit j
    let harm := ok 0 && !ok best
    let repair := !ok 0 && ok best
    if harm then guardValue := max guardValue gap
    rows := rows.push ⟨gap,repair,harm⟩
    if ok pick then hits := hits + 1
    if pick != 0 then
      moved := moved + 1
      if repair then won := won + 1
      if harm then lost := lost + 1
    -- Ties with the old answer keep it. For a strict new certificate
    -- even a tie against a later candidate must be ruled out.
    let adjusted := fun j : Nat => a[j]! + if j == 0 then cut else 0
    let mut robust := true
    for j in [0:a.size] do
      if j != pick then
        let delta := 10 * (adjusted pick - adjusted j)
        if delta < scale || (delta == scale && pick != 0) then robust := false
    if robust then safe := safe + 1
  if cal then verifyCut rows cut
  let possible := (rows.filter (fun x => x.repair && x.gap > guardValue)).size
  return [n,hits,moved,won,lost,safe,possible]

def replay (file : String) : IO Unit := do
  let rows ← IO.FS.lines file
  let mut atRow := 0
  let mut thresholds := #[]
  for (dataset,part,n) in [(0,"cal",6417),(0,"test",37792),(0,"gs",5829),
      (1,"cal",1315),(1,"test",7762),(2,"cal",15655),(2,"test",11873)] do
    let cal := part == "cal"
    for mode in (if cal then ["order","edges","relation","full"] else ["full"]) do
      unless atRow + n < rows.size do throw (IO.userError "incomplete export")
      let [d,p,m,len,threshold] := rows[atRow]!.splitOn " " | throw (IO.userError "bad header")
      let some t := threshold.toInt? | throw (IO.userError "bad threshold")
      unless d == toString dataset && p == part && m == mode && len == toString n && t ≥ 0 do
        throw (IO.userError "bad group")
      if cal && mode == "full" then thresholds := thresholds.push t
      if !cal && thresholds[dataset]! != t then throw (IO.userError "test threshold changed")
      let sums ← verifyGroup rows (atRow+1) n t cal
      IO.println (String.intercalate "," ([d,p,m] ++ sums.map toString))
      atRow := atRow + n + 1
  unless atRow == rows.size do throw (IO.userError "extra records")

def quota (file : String) (n : Nat) (cal : Bool) : IO (Int × Int) := do
  let rows ← IO.FS.lines file
  unless rows.size == n+1 do throw (IO.userError "bad quota count")
  let [count,u,w] ← readLine rows[0]! | throw (IO.userError "quota header")
  unless count == n do throw (IO.userError "wrong size")
  let mut m := 0
  let mut ge := 0
  let mut gt := 0
  let mut geGap := 0
  let mut gtGap := 0
  for i in [0:n] do
    let [ix,pos,v,g,a,b] ← readLine rows[i+1]! | throw (IO.userError "quota record")
    unless ix == i && (pos == 0 || pos == 1) && a == (if u ≤ v then 1 else 0) &&
        b == (if w ≤ g then 1 else 0) do throw (IO.userError "invalid acceptance")
    if pos == 1 then
      m := m + 1
      if u ≤ v then ge := ge+1
      if u < v then gt := gt+1
      if w ≤ g then geGap := geGap+1
      if w < g then gtGap := gtGap+1
  if cal then
    unless 4*gt < 3*m && 3*m ≤ 4*ge && 4*gtGap < 3*m && 3*m ≤ 4*geGap do
      throw (IO.userError "not the critical quota")
  IO.eprintln s!"accepted positives {ge}/{m}, gap {geGap}/{m}"
  return (u,w)

end ReplayRevisionMemory

def main (args : List String) : IO Unit := do
  let [file,cal,test] := args | throw (IO.userError "expected switches, calibration and test")
  let a ← ReplayRevisionMemory.quota cal 15655 true
  let b ← ReplayRevisionMemory.quota test 11873 false
  unless a == b do throw (IO.userError "acceptance threshold changed")
  ReplayRevisionMemory.replay file
