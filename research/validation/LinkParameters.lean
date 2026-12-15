import Research.LinkStudy.Counts
import Research.LinkStudy.Timing

/-! Exact diagnostic counts for the declared finite designs. No experiment
files, external measurements or fitted parameters are read. -/

open Research.LinkStudy

private def row (label : String) (n e k targets m q : ℕ) : IO Unit := do
  let some (good, total) := Counts.ratio (n-1) m k q |
    throw (IO.userError "infeasible target degree or source count")
  IO.println s!"{label},{n},{e},{k},{targets},{m},{q},{good},{total},ok"

private def budget (label : String) (n e : ℕ) : IO Unit := do
  let k := e/n
  let high := e%n
  if e > n*(n-1) then
    IO.println s!"{label},{n},{e},{k},{n},,,,,infeasible"
    return
  for m in [n/16,3*n/64] do
    for q in [2,16] do
      row label n e k (n-high) m q
      if high > 0 then row label n e (k+1) high m q

private def density : IO Unit := do
  IO.println "design,n,edges,degree,targets,active_sources,min_hits,layouts_passing,layouts,status"
  for n in [128,192,256,320,384,512] do
    for k in [4,8,16,32,64,128] do
      budget "fixed_degree" n (n*k)
    budget "fixed_quarter" n (n*(n-1)/4)
    budget "fixed_budget" n 8192

private def overlap : IO Unit := do
  IO.println "shared,retained,private_quota,subsets_passing,subsets"
  for o in [:17] do
    for q in [1,4] do
      let some (good,total) := Counts.ratio 16 (16-o) 12 q |
        throw (IO.userError "invalid overlap")
      IO.println s!"{o},12,{q},{good},{total}"

private def jitter : IO Unit := do
  IO.println "per_step_us,hops,center_us,radius_us,separate_from_next"
  for j in [0,50,100,200,299,300,301,500] do
    for h in [1,2,3] do
      let r := Timing.budget 0 j h
      let s := Timing.budget 0 j (h+1)
      IO.println s!"{j},{h},{h*1500},{r},{decide (r+s < 1500)}"

def main (args : List String) : IO Unit := do
  match args with
  | ["density"] => density
  | ["overlap"] => overlap
  | ["jitter"] => jitter
  | _ => throw (IO.userError "Usage: LinkParameters.lean (density|overlap|jitter)")
