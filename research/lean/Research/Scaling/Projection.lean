module

public import Mathlib

@[expose] public section

/-! LR-0074 · NSCRD. Equality of projections only propagates for the same state and continuation. -/
namespace Research.Scaling.Projection

theorem collision {X Y S Z : Type*} (p : X → Y) (step : S → Y → Z)
    {x y : X} {s t : S} (same : s = t) (lost : p x = p y) :
    step s (p x) = step t (p y) := by rw [same,lost]

theorem rank_limit {r n : ℕ} (p : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    Module.finrank ℝ p.range ≤ min r n := by
  apply le_min
  · simpa using p.finrank_range_le
  · simpa using Submodule.finrank_le p.range

theorem injective_axes {r n : ℕ} (p : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (inj : Function.Injective p) : r ≤ n := by
  simpa using LinearMap.finrank_le_finrank_of_injective inj

variable {X I : Type*} [Fintype I]

theorem invariant_sum (p : X → I → ℝ) (shift : X → X) (perm : Equiv.Perm I)
    (equivariant : ∀ x i, p (shift x) i = p x (perm i)) (x : X) :
    ∑ i, p (shift x) i = ∑ i, p x i := by
  simp_rw [equivariant]
  exact Equiv.sum_comp perm (p x)

def hierarchical {A B C : Type*} (first : A → B) (second : B → C) := second ∘ first

theorem position_loss (p : X → I → ℝ) (shift : X → X) (perm : Equiv.Perm I)
    (eqv : ∀ x i, p (shift x) i = p x (perm i)) (x : X) (moved : shift x ≠ x) :
    ¬ Function.Injective (fun y => ∑ i, p y i) :=
  fun inj => moved (inj (invariant_sum p shift perm eqv x))

def repeated {A B I : Type*} (group : A → I) (endpoint : I → B) : A → B := endpoint ∘ group

theorem tied_targets {A B I : Type*} {a b : A} (group : A → I) (endpoint : I → B)
    (shared : group a = group b) : repeated group endpoint a = repeated group endpoint b :=
  congrArg endpoint shared

end Research.Scaling.Projection
