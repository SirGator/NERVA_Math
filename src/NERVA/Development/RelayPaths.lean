import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Relation

/-!
# Reachability under parallel relay growth

For a neural graph, the relation records enabled amplitude edges on persistent IDs.
The argument applies whenever growth places a fresh relay beside an existing
directed edge, as in GradientGrowth.plan_after. Arbitrary new routing is excluded.
It ignores weights, delays, inhibition and activity. A budget is an
upper bound on the number of directed edges in the path.
-/

namespace NERVA.Development.RelayPaths

variable {N : Type}

abbrev Edges (N : Type) := N → N → Prop

inductive Within (E : Edges N) (s : N) : ℕ → N → Prop where
  | start : Within E s 0 s
  | pad {k x} : Within E s k x → Within E s (k+1) x
  | step {k x y} : Within E s k x → E x y → Within E s (k+1) y

variable {E F : Edges N} {s t u v r : N} {k : ℕ}

theorem reachable_iff : Relation.ReflTransGen E s t ↔ ∃ n, Within E s n t := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨0, .start⟩
    | tail _ edge ih =>
      obtain ⟨n, p⟩ := ih
      exact ⟨n+1, p.step edge⟩
  · rintro ⟨n, path⟩
    induction path with
    | start => exact .refl
    | pad _ ih => exact ih
    | step _ edge ih => exact ih.tail edge

private theorem project (f : N → N) (maps : ∀ a b, F a b → f a = f b ∨ E (f a) (f b))
    (p : Within F s k t) : Within E (f s) k (f t) := by
  induction p with
  | start => exact .start
  | pad _ ih => exact ih.pad
  | step _ edge ih =>
    rcases maps _ _ edge with same | hop
    · rw [← same]
      exact ih.pad
    · exact ih.step hop

/-- The selected edge u → v remains in the growth plan. -/
def parallel (E : Edges N) (u v r a b : N) : Prop :=
  E a b ∨ (a = u ∧ b = r) ∨ (a = r ∧ b = v)

def Fresh (E : Edges N) (r : N) : Prop :=
  ∀ a b, E a b → a ≠ r ∧ b ≠ r

/-- A batch may also drop arbitrary old edges. Protected endpoints cannot be
the new relay. A batch without a birth is just a subgraph operation. -/
inductive Edit (s t : N) (E F : Edges N) : Prop where
  | prune (sub : F ≤ E)
  | birth (u v r : N) (old : E u v) (fresh : Fresh E r) (src : s ≠ r) (dst : t ≠ r)
      (sub : F ≤ parallel E u v r)

/-- Collapse r onto u. Each surviving hop maps to one old hop or no hop. -/
theorem Edit.no_shortcut (edit : Edit s t E F) (path : Within F s k t) :
    Within E s k t := by
  classical
  cases edit with
  | prune sub => exact project id (fun a b h => .inr (sub a b h)) path
  | birth u v r old fresh src dst sub =>
    let f := fun a => if a = r then u else a
    have maps (a b : N) (e : F a b) : f a = f b ∨ E (f a) (f b) := by
      rcases sub a b e with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right
        simpa [f, (fresh a b h).1, (fresh a b h).2] using h
      · left
        simp [f]
      · right
        simpa [f, (fresh _ _ old).2] using old
    simpa [f, src, dst] using project f maps path

/-- Growth alone preserves every upper bound on the shortest path length. -/
theorem parallel_iff (old : E u v) (fresh : Fresh E r) (src : s ≠ r) (dst : t ≠ r) :
    Within (parallel E u v r) s k t ↔ Within E s k t := by
  constructor
  · exact (Edit.birth u v r old fresh src dst (fun _ _ h => h)).no_shortcut
  · exact project id (fun _ _ h => .inr (.inl h))

theorem no_shorter_paths (graphs : ℕ → Edges N)
    (edits : ∀ n, Edit s t (graphs n) (graphs (n+1))) (n : ℕ)
    (path : Within (graphs n) s k t) : Within (graphs 0) s k t := by
  induction n with
  | zero => exact path
  | succ n ih => exact ih ((edits n).no_shortcut path)

/-- Repeated growth and pruning cannot connect previously disconnected ports. -/
theorem no_new_reachability (graphs : ℕ → Edges N)
    (edits : ∀ n, Edit s t (graphs n) (graphs (n+1))) (n : ℕ)
    (reached : Relation.ReflTransGen (graphs n) s t) :
    Relation.ReflTransGen (graphs 0) s t := by
  obtain ⟨hops, path⟩ := reachable_iff.mp reached
  exact reachable_iff.mpr ⟨hops, no_shorter_paths graphs edits n path⟩

end NERVA.Development.RelayPaths
