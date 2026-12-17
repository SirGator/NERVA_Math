module

public import Research.AESM.ConductionPlasticity

@[expose] public section

/-! LR-0090-G. Equal local evidence and a pairwise movement budget for
conduction delays measured in natural-number ticks. -/
namespace Research.AESM.ConductionSymmetry

open ConductionPlasticity

def follows {State Input : Type*} (update : State → Input → State)
    (observe : ℕ → Input) (states : ℕ → State) : Prop :=
  ∀ i, states (i + 1) = update (states i) (observe i)

/-- The state includes all local traces and resource variables that the
deterministic update can consult. -/
theorem equal_local_state {State Input : Type*} (update : State → Input → State)
    (x y : ℕ → State) (a b : ℕ → Input)
    (left : follows update a x) (right : follows update b y)
    (initial : x 0 = y 0) (n : ℕ)
    (shared : ∀ i < n, a i = b i) : x n = y n := by
  induction n with
  | zero => exact initial
  | succ n ih =>
      rw [left n, right n, ih (fun i hi => shared i (by omega))]
      rw [shared n (by omega)]

/-- Same complete arrival and post observations suffice in the reduced
rule with identical fixed parameters. -/
theorem equal_suggestions (lo hi budget : ℕ) (x y : ℕ → ℕ)
    (a b : ℕ → ℕ × ℕ)
    (left : follows (fun d o => suggestion lo hi d budget o.1 o.2) a x)
    (right : follows (fun d o => suggestion lo hi d budget o.1 o.2) b y)
    (initial : x 0 = y 0) (n : ℕ)
    (shared : ∀ i < n, a i = b i) : x n = y n :=
  equal_local_state _ x y a b left right initial n shared

theorem pair_step {a b nextA nextB budgetA budgetB : ℕ}
    (aUp : nextA ≤ a + budgetA) (aDown : a ≤ nextA + budgetA)
    (bUp : nextB ≤ b + budgetB) (bDown : b ≤ nextB + budgetB) :
    Nat.dist nextA nextB ≤ Nat.dist a b + budgetA + budgetB := by
  unfold Nat.dist
  omega

/-- Budgets apply per contact and per update, including zero on windows
where a contact is not allowed to move. -/
theorem pair_windows (x y s t : ℕ → ℕ)
    (left : ∀ i, x (i + 1) ≤ x i + s i ∧ x i ≤ x (i + 1) + s i)
    (right : ∀ i, y (i + 1) ≤ y i + t i ∧ y i ≤ y (i + 1) + t i)
    (n : ℕ) :
    Nat.dist (x n) (y n) ≤ Nat.dist (x 0) (y 0) + ∑ i ∈ Finset.range n, (s i + t i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := pair_step (left n).1 (left n).2 (right n).1 (right n).2
      omega

/-- The box invariant permits the observed-step bound at every tick.
The arrival and post observations may vary arbitrarily. -/
theorem suggested_pair_windows (lo hi budget : ℕ) (x y : ℕ → ℕ)
    (a b : ℕ → ℕ × ℕ)
    (left : follows (fun d o => suggestion lo hi d budget o.1 o.2) a x)
    (right : follows (fun d o => suggestion lo hi d budget o.1 o.2) b y)
    (startX : x 0 ∈ Set.Icc lo hi) (startY : y 0 ∈ Set.Icc lo hi)
    (n : ℕ) :
    Nat.dist (x n) (y n) ≤ Nat.dist (x 0) (y 0) + n * (budget + budget) := by
  have bounded (d : ℕ → ℕ) (o : ℕ → ℕ × ℕ)
      (run : follows (fun d v => suggestion lo hi d budget v.1 v.2) o d)
      (start : d 0 ∈ Set.Icc lo hi) (i : ℕ) :
      d (i + 1) ≤ d i + budget ∧ d i ≤ d (i + 1) + budget := by
    have stays : ∀ j, d j ∈ Set.Icc lo hi := by
      intro j
      induction j with
      | zero => exact start
      | succ j ih =>
          rw [run j]
          exact (observed_step ih budget (o j).1 (o j).2).1
    rw [run i]
    exact (observed_step (stays i) budget (o i).1 (o i).2).2
  simpa [Nat.mul_comm] using
    pair_windows x y (fun _ => budget) (fun _ => budget)
      (bounded x a left startX) (bounded y b right startY) n

/-- When both directions are available, opposing suggestions can spend
the complete one-step pair budget from equal initial delays. -/
theorem opposing_full_steps {d budget : ℕ} (room : budget ≤ d) :
    Nat.dist (suggestion 0 (d + budget) d budget 0 budget)
      (suggestion 0 (d + budget) d budget budget 0) = budget + budget := by
  unfold Nat.dist suggestion
  split <;> split <;> omega

end Research.AESM.ConductionSymmetry
