module

public import Research.ActionChoice.Relay

@[expose] public section

/-! LR-0087. A single assay with m active sources, d transmitted
incidences per source, Z receiving cells and at most k occupied slots
per cell. Eligibility counts contacts, not spikes or distinct tasks. -/
namespace Research.Conditioning.Allocation
open Finset

variable {V : Type*} [Fintype V] {k t m d : ℕ}

def eligible (hits : V → ℕ) (threshold : ℕ) :=
  univ.filter (fun v => threshold ≤ hits v)

theorem impossible (hits : V → ℕ) (cap : ∀ i, hits i ≤ k) (low : k < t) :
    eligible hits t = ∅ := by
  ext i
  simp [eligible,lt_of_le_of_lt (cap i) low]

theorem packed_limit (hits : V → ℕ) (total : ∑ i, hits i = m*d)
    (positive : 0 < t) :
    (eligible hits t).card ≤ min (Fintype.card V) (m*d/t) := by
  refine le_min (card_le_univ _) ((Nat.le_div_iff_mul_le positive).mpr ?_)
  rw [← total]
  have spread : (∑ i ∈ eligible hits t, hits i) ≤ ∑ i, hits i :=
    sum_le_sum_of_subset (subset_univ _)
  have lower := sum_le_sum (s := eligible hits t) (fun i hi => (mem_filter.mp hi).2)
  simpa using lower.trans spread

theorem spill (hits : V → ℕ) (cap : ∀ i, hits i ≤ k) (t : ℕ) :
    ∑ i, hits i ≤ Fintype.card V * (t-1) + (eligible hits t).card * (k-(t-1)) := by
  have room (i : V) (_ : i ∈ (univ : Finset V)) :
      hits i ≤ (t-1) + if t ≤ hits i then k-(t-1) else 0 := by
    have := cap i
    split <;> omega
  have h := sum_le_sum room
  rw [sum_add_distrib,← sum_filter] at h
  simpa [eligible] using h

theorem forced_targets (hits : V → ℕ) (cap : ∀ i, hits i ≤ k)
    (total : ∑ i, hits i = m*d) (positive : 0 < t) (can : t ≤ k) :
    (m*d - Fintype.card V*(t-1)) ⌈/⌉ (k-(t-1)) ≤ (eligible hits t).card := by
  have h := spill hits cap t
  rw [total] at h
  rw [ceilDiv_le_iff_le_mul (by omega : 0 < k-(t-1)),mul_comm (k-(t-1))]
  omega

theorem same_dose :
    ∃ a b : Fin 4 → ℕ, (∀ i, a i ≤ 4 ∧ b i ≤ 4) ∧
      (∑ i, a i) = 8 ∧ (∑ i, b i) = 8 ∧
      (eligible a 3).card = 0 ∧ (eligible b 3).card = 2 :=
  ⟨fun _ => 2,fun i => if i.val < 2 then 4 else 0,by decide⟩

theorem full_tile (hits : V → ℕ) (full : ∑ i, hits i = 16*16) :
    (eligible hits 3).card ≤ 85 :=
  (packed_limit hits full (by decide : 0 < 3)).trans (le_trans (min_le_right _ _) (by decide))

theorem partial_tile (hits : V → ℕ) (partialDose : ∑ i, hits i = 12*16) :
    (eligible hits 3).card ≤ 64 :=
  (packed_limit hits partialDose (by decide : 0 < 3)).trans (le_trans (min_le_right _ _) (by decide))

end Research.Conditioning.Allocation
