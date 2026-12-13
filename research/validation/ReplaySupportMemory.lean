import Research.Model.SupportMemory

/-!
Independent evaluation of integer potentials in units of 2⁻¹⁴⁹.
The exporter supplies the answer keys as binary outcomes. No text processing
or learning code is part of this check. Input order resolves equal scores.
-/
namespace ReplaySupportMemory

def parse (row : String) : IO (List Int) := do
  let some nums := (row.splitOn " ").mapM String.toInt? | throw (IO.userError "bad numbers")
  return nums

def bit (x : Int) : Bool := x == 0 || x == 1

structure Item where
  id : Nat
  present : Int
  hit : Int
  margin : Int
  choices : Array Int
  deriving Inhabited

def csv (v : List Int) : IO Unit := IO.println (String.intercalate "," (v.map toString))

def budget (file : String) (n k small : Nat) : IO Unit := do
  let lines ← IO.FS.lines file
  unless lines.size == n do throw (IO.userError "wrong row count")
  let mut entries : Array Item := #[]
  let mut available := 0
  for i in [0:n] do
    let [id,p,h,c,a,v,w,x,y] ← parse lines[i]! | throw (IO.userError "expected scores and four masks")
    unless id == i && bit p && bit h && h ≤ p do throw (IO.userError "bad example")
    available := available + p
    entries := entries.push ⟨i,p,h,c-a,#[v,w,x,y]⟩
  let sorted := entries.qsort fun x y =>
    x.margin > y.margin || (x.margin == y.margin && x.id < y.id)
  let mut fields : List Int := [n,available]
  let sizes := #[k,small,n/4,n/2]
  for j in [0:4] do
    let count := sizes[j]!
    unless 0 < count && count < n do throw (IO.userError "bad budget")
    let mut hits := 0
    let mut absent := 0
    let mut exact := 0
    for i in [0:n] do
      let row := sorted[i]!
      let chosen : Int := if i < count then 1 else 0
      unless row.choices[j]! == chosen do throw (IO.userError "different emission")
      if chosen == 1 then
        hits := hits + row.hit
        absent := absent + 1 - row.present
        exact := exact + row.hit
      else
        exact := exact + 1 - row.present
    let difference := sorted[count-1]!.margin - sorted[count]!.margin
    unless difference ≥ 0 && exact == n - available + hits - absent do
      throw (IO.userError "bad gain or order")
    fields := fields ++ [(count : Int),hits,absent,exact,difference]
  csv fields

structure Route where
  present : Int := 0
  old : Int := 0
  fresh : Int := 0
  selected : Int := 0
  upper : Int := 0
  taken : Int := 0
  regret : Int := 0
  deriving Inhabited

def Route.exportFields (r : Route) :=
  [r.present,r.old,r.fresh,r.selected,r.upper,r.taken]

def routing (file : String) : IO Unit := do
  let rows ← IO.FS.lines file
  unless rows.size == 11873 + 2362 do throw (IO.userError "missing routes")
  let mut table : Array (Int × Bool × Bool) := #[]
  let mut fields : List Int := []
  for (start,stop) in [(0,11873),(11873,11873+2362)] do
    let mut r : Route := {}
    for i in [start:stop] do
      let [id,p,a,b,gate,result,key] ← parse rows[i]! | throw (IO.userError "short route")
      unless id == i && bit p && bit a && bit b && a ≤ p && b ≤ p &&
          key ≥ 0 && key.toNat ≤ table.size do throw (IO.userError "bad route")
      let answer := if gate > 0 then b else a
      unless answer == result do throw (IO.userError "routing mismatch")
      if key.toNat == table.size then table := table.push (gate,false,false)
      let (previous,left,right) := table[key.toNat]!
      unless previous == gate do throw (IO.userError "same cue, different gate")
      table := table.set! key.toNat (gate,left || a > b,right || b > a)
      let loss := if (gate > 0) == (b > a) then 0 else (b-a).natAbs
      r := { present := r.present + p, old := r.old + a, fresh := r.fresh + b,
             selected := r.selected + answer, upper := r.upper + max a b,
             taken := r.taken + (if gate > 0 then 1 else 0), regret := r.regret + loss }
    unless r.upper - r.selected == r.regret do throw (IO.userError "wrong routing cost")
    fields := fields ++ r.exportFields
  let mixed := (table.filter fun (_,a,b) => a && b).size
  csv (fields ++ [(table.size : Int),(mixed : Int)])

end ReplaySupportMemory

def main (args : List String) : IO Unit := do
  let [squad,reviews,wiki,routes] := args | throw (IO.userError "need four trace files")
  ReplaySupportMemory.budget squad 11873 7251 1523
  ReplaySupportMemory.budget reviews 2362 1823 19
  ReplaySupportMemory.budget wiki 6165 3335 160
  ReplaySupportMemory.routing routes
