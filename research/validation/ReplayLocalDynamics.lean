import Research.LocalDynamics.Budget

/-! LR-0084. Exact rational replay of one finite outgoing or incoming
contact list at a time. Input integers are in common weight units.
No population information, network I/O or activity feedback. -/
namespace ReplayBudget

open Research Research.LocalDynamics.Budget

variable {E : Type*} [Fintype E]

def reserve (w req : E → ℚ) := fun i => min |w i| (req i)

def freeFactor (b : ℚ) (r w : E → ℚ) : ℚ :=
  let free := b - ∑ i, r i
  let proposed := ∑ i, (|w i| - r i)
  if free < proposed then free/proposed else 1

def applyFactor (f r w : ℚ) :=
  let magnitude := r + (|w|-r)*f
  if w < 0 then -magnitude else magnitude

omit [Fintype E] in
theorem clip_exact (w req : E → ℚ) (i : E) :
    (reserve w req i : ℝ) =
      held (fun e => (w e : ℝ)) (fun e => (req e : ℝ)) i := by
  simp [reserve,held]

theorem replay_exact (b : ℚ) (w r : E → ℚ) (i : E) :
    (applyFactor (freeFactor b r w) (r i) (w i) : ℝ) =
      shrink b (fun e => (r e : ℝ)) (fun e => (w e : ℝ)) i := by
  simp only [applyFactor,freeFactor,shrink,Tissue.project,Tissue.rowTotal,rest]
  norm_cast
  split_ifs <;> simp_all

private def pairs : List ℤ → IO (List (ℚ × ℚ))
  | [] => pure []
  | [_] => throw (IO.userError "Incomplete contact pair")
  | w :: request :: more => do
    if request < 0 then throw (IO.userError "Negative protected amount")
    return ((w:ℚ),(request:ℚ)) :: (← pairs more)

private def process (line : String) : IO Unit := do
  let some (budget :: proposal) := (line.trimAscii.toString.splitOn " ").mapM String.toInt? |
    throw (IO.userError "Expected budget followed by signed weight and nonnegative request pairs")
  if budget < 0 then throw (IO.userError "Negative budget")
  let data := (← pairs proposal).toArray
  let b := (budget : ℚ)
  let w := fun i : Fin data.size => data[i].1
  let req := fun i : Fin data.size => data[i].2
  let r := reserve w req
  if b < ∑ i, r i then throw (IO.userError "Reserves exceed budget")
  let f := freeFactor b r w
  let out := fun i => applyFactor f (r i) (w i)
  let total := ∑ i, |out i|
  let before := ∑ i, |w i|
  if total ≠ min b before then throw (IO.userError "Mass mismatch")
  for i in List.finRange data.size do
    if |out i| < r i || |w i| < |out i| || w i * out i < 0 then
      throw (IO.userError "Invalid contact")
  IO.println (String.intercalate " " (([f,total] ++ (List.finRange data.size).map out).map toString))

def run : IO Unit := do
  let stream ← IO.getStdin
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    try
      process line
    catch err =>
      throw (IO.userError s!"Record {count+1}, {err}")
    count := count + 1
  if count == 0 then throw (IO.userError "No contact records")

end ReplayBudget

def main : IO Unit := ReplayBudget.run
