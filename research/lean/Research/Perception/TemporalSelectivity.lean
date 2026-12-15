module

public import Mathlib

@[expose] public section

/-! LR-0073. Distinct first arrivals can disappear in a long binary readout. -/
namespace Research.Perception.TemporalSelectivity

variable {V : Type*}

def observed (t : V → ℕ) (h : ℕ) : Set V := {i | t i ≤ h}

theorem distinct_iff (x y : V → ℕ) (h : ℕ) :
    observed x h ≠ observed y h ↔
      ∃ i, (x i ≤ h ∧ h < y i) ∨ (y i ≤ h ∧ h < x i) := by
  classical
  simp only [Ne, Set.ext_iff, observed, Set.mem_ofPred, not_forall]
  exact exists_congr fun i => by omega

theorem all_horizons_injective {x y : V → ℕ}
    (agree : ∀ h, observed x h = observed y h) : x = y := by
  funext i
  have hx : i ∈ observed y (x i) := by
    rw [← agree]
    exact Nat.le_refl (x i)
  have hy : i ∈ observed x (y i) := by
    rw [agree]
    exact Nat.le_refl (y i)
  exact le_antisymm hy hx

theorem horizon_collision :
    ∃ x y : Bool → ℕ, observed x 1 ≠ observed y 1 ∧ observed x 2 = observed y 2 := by
  refine ⟨fun i => if i then 1 else 2, fun i => if i then 2 else 1, ?_, ?_⟩
  · exact (distinct_iff _ _ _).mpr ⟨true, by decide⟩
  · ext i
    cases i <;> simp [observed]

end Research.Perception.TemporalSelectivity
