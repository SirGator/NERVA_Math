module

public import Mathlib

@[expose] public section

/-! LR-0074 · NSCRD. Observed binary activity sets, stratified by support size. -/
namespace Research.Scaling.DiscreteCapacity

open Finset
def sparse (n a : ℕ) : Finset (Finset (Fin n)) :=
  (range (a+1)).biUnion fun j => powersetCard j univ

theorem mem_sparse {n a : ℕ} (s : Finset (Fin n)) : s ∈ sparse n a ↔ s.card ≤ a := by
  simp [sparse, mem_powersetCard]

theorem sparse_count (n a : ℕ) :
    (sparse n a).card = ∑ j ∈ range (a+1), n.choose j := by
  unfold sparse
  rw [card_biUnion]
  · simp
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ x y => ne ((mem_powersetCard.mp x).2.symm.trans
    (mem_powersetCard.mp y).2)

theorem binary_floor {m n : ℕ} (f : Fin m → Fin n → Bool) (inj : Function.Injective f) :
    Nat.clog 2 m ≤ n := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

theorem binary_count (n : ℕ) : Fintype.card (Fin n → Bool) = 2^n := by simp

theorem sparse_floor {m n a : ℕ} (f : Fin m → Finset (Fin n)) (inj : Function.Injective f)
    (bound : ∀ i, (f i).card ≤ a) : m ≤ ∑ j ∈ range (a+1), n.choose j := by
  let code : Fin m → ↥(sparse n a) := fun i => ⟨f i, (mem_sparse _).mpr (bound i)⟩
  have unique : Function.Injective code := fun _ _ h => inj (congrArg Subtype.val h)
  simpa [sparse_count] using Fintype.card_le_of_injective code unique

end Research.Scaling.DiscreteCapacity
