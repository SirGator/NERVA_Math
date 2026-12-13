import Research.Model.RegionalRecall

/-! Audit external integer scores and six final-state exports. The histories,
learned contacts and topologies are inputs, not inferred by Lean. -/
namespace ReplayRegionalRecall
open Research.RegionalRecall

def parse (row : String) (width : Nat) : IO (Array Nat) := do
  let some ns := (row.splitOn " ").mapM String.toNat? | throw (IO.userError "numbers")
  unless ns.length == width do throw (IO.userError "record width")
  return ns.toArray

def win (s : Array Nat) (i y : Nat) : Bool :=
  (List.range 4).all fun k => k == y || s[4*i+k]! < s[4*i+y]!

def audit (file : String) : IO Unit := do
  let text ← IO.FS.lines file
  unless text.size == 72 * 33 do throw (IO.userError "trial count")
  let mut totals := Array.replicate 3 (0 : Nat)
  let mut perfect := totals
  for i in [0:72] do
    let row ← parse text[33*i]! 5
    let mode := i % 3
    unless row[0]! == 27031 + (i / 3) % 8 && row[1]! == 1024 * 4^(i / 24) &&
        row[2]! == mode do throw (IO.userError "trial order")
    let mut hits := 0
    let mut quartets := 0
    for j in [1:33] do
      let r ← parse text[33*i+j]! 18
      let a := r[0]!
      let b := r[1]!
      unless a < 4 && b < 4 && a != b do throw (IO.userError "pair")
      let s := r.extract 2 18
      let m : Scores := fun h q =>
        let l := 4 * (2 * h.toNat + q.toNat)
        (s[l+a]! : Int) - (s[l+b]! : Int)
      let mut n := 0
      for k in [0:4] do
        if win s k (if k == 0 || k == 3 then a else b) then n := n + 1
      unless n ≤ count m do throw (IO.userError "pairwise score")
      if n == 4 then
        unless 4 ≤ cross m do throw (IO.userError "additive perfect score")
        quartets := quartets + 1
      hits := hits + n
    unless hits == row[3]! && quartets == row[4]! do throw (IO.userError "incorrect totals")
    totals := totals.modify mode (· + hits)
    perfect := perfect.modify mode (· + quartets)
  IO.println s!"scores {totals} quartets {perfect}"

-- Binary addition of 12 bit masks. Each lane needs four bits for its count.
-- This audit uses a different representation than the Rust cumulative masks.
def incoming (rows : Array (Array Nat)) (r : Array Nat) (half : Nat) : UInt64 × UInt64 := Id.run do
  let mut bits := Array.replicate 4 (0 : UInt64)
  for j in [1:13] do
    let mut carry := (rows[r[j]!]!)[13 + half]!.toUInt64
    for k in [0:4] do
      let bit := bits[k]!
      bits := bits.set! k (bit ^^^ carry)
      carry := carry &&& bit
  let mut enough : UInt64 := ~~~0
  let mut any : UInt64 := 0
  for k in [0:4] do
    let bit := bits[k]!
    any := any ||| bit
    enough := if r[0]!.testBit k then bit &&& enough else bit ||| enough
  return (enough, any)

def states (path : String) : IO Unit := do
  let lines ← IO.FS.lines path
  unless lines.size == 4097 do throw (IO.userError "cell count")
  let y ← parse lines[0]! 129
  unless y[0]! == 4096 && (y.extract 1 129).all (· < 4) do throw (IO.userError "labels")
  let rows ← (lines.extract 1 lines.size).mapM (parse · 21)
  let mut changed := Array.replicate 2 (0 : UInt64)
  let mut scores := Array.replicate 512 (0 : Nat)
  for i in [0:4096] do
    let r := rows[i]!
    let edges := (r.extract 1 13).toList
    unless 2 ≤ r[0]! && r[0]! ≤ 8 && r[1]! == (i+4095)%4096 &&
        edges.all (fun e => e < 4096 && e != i) && edges.eraseDups.length == 12 &&
        (r.extract 13 17).all (· < 2^64) && (r.extract 17 21).all (· ≤ 192) do
      throw (IO.userError "cell row")
    for half in [0:2] do
      let (next, someInput) := incoming rows r half
      let diff := next ^^^ r[13+half]!.toUInt64
      changed := changed.modify half (· ||| diff)
      let spikes := (someInput &&& r[15+half]!.toUInt64).toNat
      if spikes != 0 then
        for bit in [0:64] do
          if spikes.testBit bit then
            for k in [0:4] do
              scores := scores.modify (4 * (64 * half + bit) + k) (· + r[17+k]!)
  let mut fixed := 0
  let mut hits := 0
  let mut perfect := 0
  let mut stable := 0
  for j in [0:32] do
    let mut allFixed := true
    let mut allCorrect := true
    for k in [0:4] do
      let i := 4*j+k
      let unchanged := !(changed[i/64]!.toNat.testBit (i%64))
      let ok := win scores i y[i+1]!
      fixed := fixed + unchanged.toNat
      hits := hits + ok.toNat
      allFixed := allFixed && unchanged
      allCorrect := allCorrect && ok
    perfect := perfect + allCorrect.toNat
    stable := stable + (allFixed && allCorrect).toNat
  IO.println s!"{(System.FilePath.mk path).fileName.getD path} {fixed} {hits} {perfect} {stable}"

end ReplayRegionalRecall

def main (args : List String) : IO Unit := do
  let data :: files := args | throw (IO.userError "expected scores and six state files")
  unless files.length == 6 do throw (IO.userError "expected six state files")
  ReplayRegionalRecall.audit data
  for path in files do ReplayRegionalRecall.states path
