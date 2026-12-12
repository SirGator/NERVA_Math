import Research.Model.FrozenLab
import Research.Model.FrozenCycles
import Research.Model.FrozenMotor
import Mathlib.Tactic.Ring

/-! Audit of an immutable export. None of the following specifications are
inputs to the algorithm that proposes terms. -/
namespace Research.FrozenLab

theorem grid_spec (x y : Nat) : grid x y = x * y := by
  induction x with
  | zero => simp [grid]
  | succ x ih =>
    change grid x y + y = (x + 1) * y
    rw [ih, Nat.succ_mul]

example : grid 3 4 = 4 + 4 + 4 := by decide

theorem triangle (x : Nat) : 2 * steps x 0 + x = x * x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    change 2 * (steps x 0 + x) + (x + 1) = (x + 1) * (x + 1)
    calc
      _ = 2 * steps x 0 + x + (2 * x + 1) := by ring
      _ = _ := by rw [ih]; ring

theorem decompose (x y : Nat) : steps x y = x * y + steps x 0 := by
  induction x with
  | zero => simp [steps]
  | succ x ih =>
    change steps x y + (x + y) = (x + 1) * y + (steps x 0 + x)
    rw [ih]
    ring

theorem steps_spec (x y : Nat) : steps x y = x * y + x * (x - 1) / 2 := by
  rw [decompose]
  cases x with
  | zero => simp [steps]
  | succ x =>
    have h := triangle (x + 1)
    rw [Nat.mul_succ (x + 1)] at h
    simp only [Nat.succ_sub_one]
    omega

theorem all_proposals : identities := by
  have one (y : Nat) : steps 1 y = y := by simp [steps]
  unfold identities
  intro x y
  simp only [grid_spec, Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.mul_one, one]
  rw [decompose x y]
  simp [Nat.add_comm, Nat.mul_comm]

theorem all_inferences : clauses := by
  unfold clauses
  intro A B C
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h p <;>
    first | exact h.1 (h.2 p) | exact h.2 (h.1 p)

theorem highest (xs : List Int) : ruler xs = xs.max? := by
  have update : (fun s i : Int => if s < i then i else s) = max := by
    funext s i
    rw [Int.max_def]
    split <;> split <;> omega
  cases xs with
  | nil => rfl
  | cons x xs =>
    change some ((x :: xs).foldl (fun s i => if s < i then i else s) x) =
      some (xs.foldl max x)
    rw [update, List.foldl_cons, max_self]

theorem lowest (xs : List Int) : inverted xs = xs.min? := by
  have update : (fun s i : Int => if s < i then s else i) = min := by
    funext s i
    rw [Int.min_def]
    split <;> split <;> omega
  cases xs with
  | nil => rfl
  | cons x xs =>
    change some ((x :: xs).foldl (fun s i => if s < i then s else i) x) =
      some (xs.foldl min x)
    rw [update, List.foldl_cons, min_self]

theorem stacks_spec (groups : List (Nat × Nat × Nat)) :
    Research.FrozenLab.stacks groups = (groups.map fun (x, y, z) =>
      Int.ofNat (z * (x * y + x * (x - 1) / 2))).max? := by
  simp only [Research.FrozenLab.stacks, highest, grid_spec, steps_spec]

end Research.FrozenLab

namespace Research.FrozenCycles

open Research.FrozenLab

-- A stored operation invokes the actual laboratory definitions.
def recalled (op n x : Nat) : Nat :=
  min 15 (match op with
    | 0 => n
    | 1 => x
    | 2 => n + x
    | 3 => grid n x
    | 4 => steps n x
    | 5 => steps x n
    | 6 => ((ruler [n, x]).getD 0).toNat
    | _ => ((inverted [n, x]).getD 0).toNat)

-- Independent arithmetic specification of the eight apparatus stations.
def station (op n x : Nat) : Nat :=
  min 15 (match op with
    | 0 => n
    | 1 => x
    | 2 => n + x
    | 3 => n * x
    | 4 => n * x + n * (n - 1) / 2
    | 5 => x * n + x * (x - 1) / 2
    | 6 => max n x
    | _ => min n x)

theorem operators : recalled = station := by
  funext op n x
  have high : ((ruler [n, x]).getD 0).toNat = max n x := by
    rw [highest]
    change (max (Int.ofNat n) (Int.ofNat x)).toNat = max n x
    simp [Int.max_def, Nat.max_def]
    split <;> simp
  have low : ((inverted [n, x]).getD 0).toNat = min n x := by
    rw [lowest]
    change (min (Int.ofNat n) (Int.ofNat x)).toNat = min n x
    simp [Int.min_def, Nat.min_def]
    split <;> simp
  simp only [recalled, station, grid_spec, steps_spec, high, low]

def run (f : Nat → Nat → Nat → Nat) (word inputs : List Nat) : Nat :=
  (inputs.foldl (fun (t, n) x =>
    (t + 1, f (word[t % word.length]?.getD 0) n x)) (0, 2)).2

-- No assumption about an upper bound on the number of input symbols.
theorem frozen_data :
    trials.length = 60 ∧ ∀ t ∈ trials,
    t.selected = t.target ∧ t.target ≠ [] ∧ (∀ j ∈ t.target, j < 8) ∧
    6 ≤ t.measurements ∧ t.measurements ≤ 13 := by decide

theorem frozen_transfer (t : Trial) (member : t ∈ trials) (inputs : List Nat) :
    run recalled t.selected inputs = run station t.target inputs := by
  rw [operators, (frozen_data.2 t member).1]

-- The contradiction comes from a recorded training probe. The evaluator's
-- shortest post-hoc witness is a different input.
theorem self_correction :
    run recalled draft probe = forecast ∧ forecast ≠ observed ∧
    ∃ t ∈ trials, trials[24]? = some t ∧ run station t.target probe = observed ∧
      run recalled t.selected probe = observed := by
  have bound : 24 < trials.length := by decide
  exact ⟨by decide, by decide, trials[24], List.getElem_mem bound,
    getElem?_pos trials 24 bound, rfl, rfl⟩

end Research.FrozenCycles

namespace Research.FrozenMotor
open Research.FrozenCycles

def valid (width : Nat) (samples : List Row) : Prop :=
  ∀ row ∈ samples, 2 ≤ row.1.length ∧ row.1.length ≤ 6 ∧ (∀ op ∈ row.1, op < 8) ∧
    row.2.length = width ∧ ∀ output ∈ row.2,
    output.1 = row.1 ∧ 0 < output.2 ∧ output.2 ≤ 144

-- Verify the frozen records by kernel computation. Each row is one
-- machine, repeated under two or twenty-one experimental conditions.
set_option maxHeartbeats 1600000 in
theorem records :
    feedback.length = 60 ∧ valid 2 feedback ∧ sweep.length = 30 ∧ valid 21 sweep := by
  unfold valid
  decide

theorem transfer (row : Row) (output : List Nat × Nat)
    (member : row ∈ feedback ∨ row ∈ sweep) (emitted : output ∈ row.2)
    (inputs : List Nat) : run recalled output.1 inputs = run station row.1 inputs := by
  have eq : output.1 = row.1 := by
    rcases member with h | h
    · exact ((records.2.1 row h).2.2.2.2 output emitted).1
    · exact ((records.2.2.2 row h).2.2.2.2 output emitted).1
  rw [operators, eq]

def within (samples : List Row) (col budget : Nat) : Nat :=
  (samples.filter fun r => match r.2[col]? with
    | some (_, n) => n ≤ budget
    | none => false).length

set_option maxHeartbeats 1600000 in
theorem budget_effect :
    within feedback 0 12 = 59 ∧ within feedback 1 12 = 4 ∧
    (List.range 21).map (fun i => within sweep i 12) =
      [3,12,26,30,30,30,30, 0,12,28,30,30,30,30, 1,13,27,30,30,30,30] ∧
    (∀ i ∈ List.range 21, within sweep i 20 = 30) := by decide

end Research.FrozenMotor
