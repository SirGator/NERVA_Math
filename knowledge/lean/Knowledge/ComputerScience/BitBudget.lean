import Mathlib

/-!
# Finite bit representations and exact reconstruction

Sources / inspiration: MATHLIB, SHANNON.
Draft v0.5. Original simplified formalization; not compiled.
Theorems are proof attempts; open propositions assert no empirical truth.
-/

namespace Knowledge.ComputerScience.BitBudget

def Bits (n : ℕ) := Fin n → Bool
def Exact (e : M → Bits n) (d : Bits n → M) : Prop := ∀ x, d (e x) = x
theorem exact_injective (e : M → Bits n) (d : Bits n → M) (h : Exact e d) : Function.Injective e := by intro x y he; rw [← h x,← h y,he]
theorem collision_impossible (e : M → Bits n) (d : Bits n → M) (x y : M) (h : x ≠ y) (he : e x = e y) : ¬ Exact e d := by intro hx; exact h (exact_injective e d hx he)
theorem zero_bit_collision (x y : Bits 0) : x = y := by funext i; exact Fin.elim0 i
def CapacityTarget [Fintype M] (n : ℕ) : Prop := Fintype.card M ≤ 2^n

end Knowledge.ComputerScience.BitBudget
