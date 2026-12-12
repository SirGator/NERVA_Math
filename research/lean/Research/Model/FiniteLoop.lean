module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Prod
public section

/-! Termination of expanding programs over finite data. No specific update
rule, task, measured output or neural state enters this argument. -/
namespace Research.FiniteLoop

variable {α : Type} (f : Set α → Set α) (s : Set α)

def run : Nat → Set α
  | 0 => s
  | n + 1 => let r := run n; r ∪ f r

theorem includes (n : Nat) : s ⊆ run f s n := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih => exact fun _ hx => Or.inl (ih hx)

theorem invariant {t : Set α} (init : s ⊆ t) (safe : ∀ r ⊆ t, f r ⊆ t) (n : Nat) :
    run f s n ⊆ t := by
  induction n with
  | zero => exact init
  | succ n ih => exact Set.union_subset ih (safe _ ih)

-- A Python loop may stop at the first unchanged round.
theorem unchanged (n k : Nat) (h : run f s n = run f s (n + 1)) :
    run f s n = run f s (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, run, ← ih]
    exact h

variable [Finite α]

-- Even if f is not monotone, each unfinished round adds at least one fact.
theorem progress (n : Nat) (h : run f s n ≠ run f s (n + 1)) :
    s.ncard + (n + 1) ≤ (run f s (n + 1)).ncard := by
  have step : (run f s n).ncard < (run f s (n + 1)).ncard :=
    Set.ncard_lt_ncard (ssubset_of_subset_of_ne (fun _ hx => Or.inl hx) h)
  induction n with
  | zero => exact step
  | succ n ih =>
    have prev : run f s n ≠ run f s (n + 1) := by
      intro eq
      exact h (eq.symm.trans (unchanged f s n 2 eq))
    have less : (run f s n).ncard < (run f s (n + 1)).ncard :=
      Set.ncard_lt_ncard (ssubset_of_subset_of_ne (fun _ hx => Or.inl hx) prev)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev less) step)

noncomputable def settle := run f s (Nat.card α)

theorem closed : f (settle f s) ⊆ settle f s := by
  have eq : run f s (Nat.card α) = run f s (Nat.card α + 1) := by
    by_contra h
    have le := (progress f s _ h).trans (Set.ncard_le_card _)
    omega
  intro x hx
  unfold settle
  exact eq.symm ▸ (show x ∈ run f s (Nat.card α + 1) from Or.inr hx)

end Research.FiniteLoop
