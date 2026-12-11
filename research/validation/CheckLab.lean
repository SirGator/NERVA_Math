import Research.Model.FrozenLab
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
