module

public import Mathlib

@[expose] public section

/-! LR-0073. A finite horizon for the influence of a new population in discrete dynamics. -/
namespace Research.Perception.DevelopmentalIntegration

variable {V S : Type*} (edge : V → V → Prop)

/-- Recurrent state retention counts as one time step. -/
def cone (novel : V → Prop) : ℕ → V → Prop
  | 0, i => novel i
  | t+1, i => cone novel t i ∨ ∃ j, edge j i ∧ cone novel t j

variable (novel : V → Prop) (x y : ℕ → V → S)

theorem influence_needs_route
    (start : ∀ i, x 0 i ≠ y 0 i → novel i)
    (locality : ∀ t i, x t i = y t i → (∀ j, edge j i → x t j = y t j) →
      x (t+1) i = y (t+1) i) (t : ℕ) (i : V) :
    x t i ≠ y t i → cone edge novel t i := by
  induction t generalizing i with
  | zero => exact start i
  | succ t ih =>
    intro h
    by_cases same : x t i = y t i
    · have witness : ¬ ∀ j, edge j i → x t j = y t j := fun all => h (locality t i same all)
      push Not at witness
      obtain ⟨j,e,diff⟩ := witness
      exact Or.inr ⟨j,e,ih j diff⟩
    · exact Or.inl (ih i same)

theorem no_shortcut (depth : V → ℕ) (start : ∀ i, novel i → depth i = 0)
    (step : ∀ j i, edge j i → depth i ≤ depth j + 1) (t : ℕ) (i : V) :
    cone edge novel t i → depth i ≤ t := by
  induction t generalizing i with
  | zero => intro h; exact (start i h).le
  | succ t ih =>
    rintro (h | ⟨j,e,h⟩)
    · exact (ih i h).trans (Nat.le_succ _)
    · exact (step j i e).trans (Nat.succ_le_succ (ih j h))

theorem route_without_effect :
    cone (fun _ _ : Bool => True) (fun i => i = true) 1 false ∧
      ∃ x y : ℕ → Bool → ℕ, x 0 true ≠ y 0 true ∧
        (∀ t i, x (t+1) i = 0 ∧ y (t+1) i = 0) ∧ x 1 false = y 1 false := by
  exact ⟨Or.inr ⟨true, trivial, rfl⟩, fun _ _ => 0,
    fun t i => if t = 0 ∧ i = true then 1 else 0, by simp, by simp, by simp⟩

end Research.Perception.DevelopmentalIntegration
