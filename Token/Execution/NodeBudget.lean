module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace NERVA.Token.NodeBudget

open scoped BigOperators

/-- A decision may vary between visits to the same syntactic branch.
The path records child positions and repetition indices from leaf to root. -/
abbrev Decisions := List ℕ → Bool

/-- A plan cost model with a structural upper bound valid for every execution path. -/
structure Cost where
  visits : Decisions → List ℕ → ℕ
  bound : ℕ
  visits_le_bound : ∀ decisions path, visits decisions path ≤ bound

/-- A mechanism call or an empty composition both visit one interpreter node. -/
def leaf : Cost where
  visits := fun _ _ => 1
  bound := 1
  visits_le_bound := fun _ _ => Nat.le_refl _

/-- Sequences and forks execute all children. A fork's join is included in
the visit to the fork node, as in the interpreter's dispatch loop. -/
def allChildren {n : ℕ} (children : Fin n → Cost) : Cost where
  visits decisions path :=
    1 + ∑ child : Fin n, (children child).visits decisions (child.val :: path)
  bound := 1 + ∑ child : Fin n, (children child).bound
  visits_le_bound decisions path :=
    Nat.add_le_add_left
      (Finset.sum_le_sum fun child _ => (children child).visits_le_bound decisions (child.val :: path)) 1

/-- A condition visits only one arm. -/
def branch (yes no : Cost) : Cost where
  visits decisions path :=
    1 + if decisions path then yes.visits decisions (0 :: path)
        else no.visits decisions (1 :: path)
  bound := 1 + max yes.bound no.bound
  visits_le_bound decisions path := by
    apply Nat.add_le_add_left
    split
    · exact (yes.visits_le_bound decisions _).trans (Nat.le_max_left _ _)
    · exact (no.visits_le_bound decisions _).trans (Nat.le_max_right _ _)

/-- A bounded repeat visits its body once per iteration. Each iteration
has its own decision path, even though its static body is shared. -/
def repeatCost (count : ℕ) (body : Cost) : Cost where
  visits decisions path := 1 + ∑ index : Fin count, body.visits decisions (index.val :: path)
  bound := 1 + count * body.bound
  visits_le_bound decisions path := by
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ : Fin count, body.bound :=
        Finset.sum_le_sum fun index _ => body.visits_le_bound decisions (index.val :: path)
      _ = count * body.bound := by simp

/-- The budget check suffices for all branch choices in a composed plan. -/
theorem stays_within_budget (plan : Cost) (budget : ℕ) (h : plan.bound ≤ budget)
    (decisions : Decisions) :
    plan.visits decisions [] ≤ budget :=
  (plan.visits_le_bound decisions []).trans h

/-- Regression model for the homogeneous interpreter test with two empty fork arms. -/
example : (repeatCost 100 (allChildren (n := 2) fun _ => leaf)).bound = 301 := by
  simp [repeatCost, allChildren, leaf]

end NERVA.Token.NodeBudget
