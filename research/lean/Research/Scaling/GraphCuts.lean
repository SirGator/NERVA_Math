module

public import Mathlib
public import Research.Scaling.Coverage

@[expose] public section

/-! LR-0074 · NSCRD. An observation behind a cut must factor through its transcript. -/
namespace Research.Scaling.GraphCuts

open Foundations Coverage
variable {n s : ℕ}

theorem bit_cut {m c : ℕ} {Y : Type*} (log : Fin m → Fin c → Bool)
    (read : (Fin c → Bool) → Y) (sep : Function.Injective (read ∘ log)) :
    m ≤ 2^c := by
  have inj : Function.Injective log := fun _ _ h => sep (congrArg read h)
  simpa using Fintype.card_le_of_injective log inj

theorem degree_limit (g : Circuit n s) (d : ℕ) (cap : ∀ i, degree g.dst i ≤ d) :
    s ≤ n*d := (direct g.src g.dst (fun _ => Nat.zero_le _) cap).2

theorem simple_limit (g : Circuit n s) (noLoop : ∀ e, g.src e ≠ g.dst e)
    (unique : Function.Injective (fun e => (g.src e, g.dst e))) : s ≤ n*(n-1) := by
  apply degree_limit g
  intro i
  let incoming := Finset.univ.filter (fun e => g.dst e = i)
  have noSelf : incoming.image g.src ⊆ Finset.univ.erase i := by
    intro x h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    have ne := noLoop e
    rw [(Finset.mem_filter.mp he).2] at ne
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  have single : Set.InjOn g.src ↑incoming := by
    intro x hx y hy same
    exact unique (Prod.ext same ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
  have b := Finset.card_le_card noSelf
  rw [Finset.card_image_of_injOn single, Finset.card_erase_of_mem (Finset.mem_univ _)] at b
  simpa [incoming, degree] using b

end Research.Scaling.GraphCuts
