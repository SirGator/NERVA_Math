module

public import Mathlib
public import Research.Perception.DevelopmentalIntegration

@[expose] public section

/-! LR-0074 · NSCRD. Time-respecting transmission in a delayed, possibly varying graph. -/
namespace Research.Scaling.Locality

variable {V S : Type*}
-- edge u v t d means a message leaves u at t and arrives at v after d ticks.
inductive Arrival (edge : V → V → ℕ → ℕ → Prop) (source : V → Prop) : V → ℕ → Prop
  | start {v} : source v → Arrival edge source v 0
  | keep {v t} : Arrival edge source v t → Arrival edge source v (t+1)
  | send {u v t d} : Arrival edge source u t → edge u v t d → 0 < d →
      Arrival edge source v (t+d)

variable (edge : V → V → ℕ → ℕ → Prop) (source : V → Prop)

theorem causal_arrival (x y : ℕ → V → S)
    (initial : ∀ v, x 0 v ≠ y 0 v → source v)
    (localRule : ∀ t v, x (t+1) v ≠ y (t+1) v →
      x t v ≠ y t v ∨ ∃ u a d, edge u v a d ∧ 0 < d ∧ t+1 = a+d ∧ x a u ≠ y a u)
    (t : ℕ) (v : V) : x t v ≠ y t v → Arrival edge source v t := by
  induction t using Nat.strong_induction_on generalizing v with
  | ind t ih =>
    intro diff
    cases t with
    | zero => exact .start (initial v diff)
    | succ k =>
      rcases localRule k v diff with prev | ⟨u,a,d,e,pos,time,prior⟩
      · exact .keep (ih k (by omega) v prev)
      · rw [time]
        exact .send (ih a (by omega) u prior) e pos

/-- Apply with a shortest-distance potential, or any certified lower bound. -/
theorem delay_floor (distance : V → ℕ) (zero : ∀ v, source v → distance v = 0)
    (edgeBound : ∀ u v t d, edge u v t d → distance v ≤ distance u + d)
    {v t} (route : Arrival edge source v t) : distance v ≤ t := by
  induction route with
  | start h => exact (zero _ h).le
  | keep _ ih => exact Nat.le_succ_of_le ih
  | send _ e _ ih => exact (edgeBound _ _ _ _ e).trans (Nat.add_le_add_right ih _)

theorem no_path (allowed : V → Prop) (base : ∀ v, source v → allowed v)
    (closed : ∀ u v t d, edge u v t d → allowed u → allowed v)
    {v t} (outside : ¬ allowed v) : ¬ Arrival edge source v t := by
  intro route
  apply outside
  clear outside
  induction route with
  | start h => exact base _ h
  | keep _ ih => exact ih
  | send _ e _ ih => exact closed _ _ _ _ e ih

end Research.Scaling.Locality
