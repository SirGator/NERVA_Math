module

public import Mathlib

@[expose] public section

/-! A deterministic camera starts inside a finite line of positions.
The cap belongs to the world state, not the current image. An observation
can identify a fixed point only if the delivered feedback distinguishes
motion from no motion for the queried transition. -/
namespace Research.ActionChoice.CameraEndpoint

inductive Move
  | left
  | right
  deriving DecidableEq

def advance (limit : ℕ) (move : Move) (position : ℕ) : ℕ :=
  match move with
  | .left => position - 1
  | .right => min limit (position + 1)

def replay (limit : ℕ) (move : Move) (start count : ℕ) : ℕ :=
  ((advance limit move)^[count]) start

theorem right_run (limit start count : ℕ) (inside : start ≤ limit) :
    replay limit .right start count = min limit (start + count) := by
  induction count with
  | zero => simp [replay, Nat.min_eq_right inside]
  | succ n ih =>
    change (advance limit Move.right)^[n + 1] start = _
    rw [Function.iterate_succ_apply']
    change advance limit .right (replay limit .right start n) = _
    rw [ih]
    change min limit (min limit (start + n) + 1) = min limit (start + (n + 1))
    omega

theorem left_run (limit start count : ℕ) :
    replay limit .left start count = start - count := by
  induction count with
  | zero => simp [replay]
  | succ n ih =>
    change (advance limit Move.left)^[n + 1] start = _
    rw [Function.iterate_succ_apply']
    change advance limit .left (replay limit .left start n) = _
    rw [ih]
    change start - n - 1 = start - (n + 1)
    omega

theorem right_stops_iff {limit position : ℕ} (inside : position ≤ limit) :
    advance limit .right position = position ↔ position = limit := by
  change min limit (position + 1) = position ↔ position = limit
  omega

/-- The same image and proposed motor port cannot predict both outcomes
when the hidden cap may be at the current position or one step beyond. -/
theorem same_image_action {Image : Type*} (view : ℕ → Image)
    (predict : Image → Move → Bool) (position : ℕ) :
    ¬ (predict (view position) .right = decide (advance position .right position ≠ position) ∧
      predict (view position) .right = decide (advance (position + 1) .right position ≠ position)) := by
  have blocked : advance position .right position = position := (right_stops_iff le_rfl).2 rfl
  have free : advance (position + 1) .right position = position + 1 := by simp [advance]
  rw [blocked, free]
  cases predict (view position) .right <;> simp

/-- Both hidden caps give the identical pose history through the lower
cap, including every successful move. The next repeated action separates them. -/
theorem hidden_limit_prefix (limit : ℕ) :
    (∀ n ≤ limit, replay limit .right 0 n = n ∧ replay (limit + 1) .right 0 n = n) ∧
      replay limit .right 0 (limit + 1) = limit ∧
      replay (limit + 1) .right 0 (limit + 1) = limit + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n within
    rw [right_run _ _ _ (Nat.zero_le _), right_run _ _ _ (Nat.zero_le _)]
    simp only [zero_add, Nat.min_eq_right within, Nat.min_eq_right (show n ≤ limit + 1 by omega),
      and_self]
  · rw [right_run _ _ _ (Nat.zero_le _)]
    simp
  · rw [right_run _ _ _ (Nat.zero_le _)]
    simp

/-- A completed feedback receipt with the unchanged code identifies the
cap if the one possible forward move would have changed that code. -/
theorem confirmed_limit {Image : Type*} (view : ℕ → Image)
    {position limit : ℕ} (inside : position ≤ limit)
    (detect : position < limit → view (position + 1) ≠ view position)
    {received : Option Image} (complete : received = some (view (advance limit .right position))) :
    received = some (view position) ↔ position = limit := by
  constructor
  · intro unchanged
    have same := Option.some.inj (complete.symm.trans unchanged)
    by_contra interior
    have below : position < limit := lt_of_le_of_ne inside interior
    have moves : advance limit .right position = position + 1 :=
      Nat.min_eq_right (by omega)
    exact detect below (moves ▸ same)
  · intro endpoint
    rw [complete, (right_stops_iff inside).2 endpoint]

/-- At the same full state, maintaining the same deterministic rule
preserves a previously verified no-op through any number of repetitions. -/
theorem stable_noop {State Action : Type*} (step : State → Action → State)
    (state : State) (action : Action) (verified : step state action = state) (count : ℕ) :
    (fun s => step s action)^[count] state = state := by
  induction count with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, verified]

/-- A finite run of the alternate action crosses the lower bound of the
visited positions, if these actions are executed and the bound is positive. -/
theorem turn_reaches_new {limit floor count : ℕ} {visited : Set ℕ}
    (prior : ∀ pose ∈ visited, floor ≤ pose) (hasLowerPose : 0 < floor)
    (longEnough : limit - floor < count) :
    (∀ n, replay limit .right limit n = limit) ∧
      replay limit .left limit count ∉ visited := by
  refine ⟨?_, ?_⟩
  · intro n
    rw [right_run _ _ _ le_rfl, Nat.min_eq_left (by omega)]
  · intro old
    have bound := prior _ old
    rw [left_run] at bound
    omega

end Research.ActionChoice.CameraEndpoint
