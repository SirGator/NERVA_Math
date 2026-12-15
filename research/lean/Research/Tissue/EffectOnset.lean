module

public import Mathlib

@[expose] public section

/-! LR-0072. Binary electrode sets read at two horizons on the *same*
continuation. A longer interval adds cells, but may remove information. -/
namespace Research.Tissue.EffectOnset

open Finset
variable {Cell : Type*} [DecidableEq Cell]

def hits (response pattern : Finset Cell) : ℕ := (response ∩ pattern).card

def wins (response wanted other : Finset Cell) : Prop :=
  hits response other < hits response wanted

variable (early late wanted other : Finset Cell)

theorem split_hits (h : Disjoint early late) :
    hits (early ∪ late) wanted = hits early wanted + hits late wanted := by
  unfold hits
  rw [union_inter_distrib_right]
  exact card_union_of_disjoint (h.mono inter_subset_left inter_subset_left)

/-- The early margin must exceed the *net* extra support of the rival.
A tie at the second horizon already invalidates a strict decision. -/
theorem late_win_iff (h : Disjoint early late) :
    wins (early ∪ late) wanted other ↔
      (hits late other : ℤ) - hits late wanted <
        (hits early wanted : ℤ) - hits early other := by
  unfold wins
  rw [split_hits _ _ _ h, split_hits _ _ _ h]
  omega

theorem protected_margin (h : Disjoint early late)
    (margin : hits early other + late.card < hits early wanted) :
    wins (early ∪ late) wanted other := by
  rw [late_win_iff _ _ _ _ h]
  have bound : hits late other ≤ late.card := card_le_card inter_subset_left
  omega

theorem saturation_tie (h : wanted.card = other.card)
    (hw : wanted ⊆ early) (ho : other ⊆ early) : ¬ wins early wanted other := by
  simp [wins, hits, inter_eq_right.mpr hw, inter_eq_right.mpr ho, h]

theorem spreading_loss :
    wins ({0} : Finset ℕ) {0} {1} ∧ ¬ wins ({0, 1} : Finset ℕ) {0} {1} := by
  simp [wins, hits]

/-- A causal path with at least two hops cannot account for a spike
at the first arrival. This does not exclude old activity in the same bin. -/
theorem one_hop {delay hops elapsed : ℕ} (d : 0 < delay)
    (nonempty : 0 < hops) (causal : hops * delay ≤ elapsed)
    (gate : elapsed < 2 * delay) : hops = 1 := by
  have bound : hops < 2 := lt_of_mul_lt_mul_right (causal.trans_lt gate) d.le
  omega

/-- Subtracting cells already active under omission preserves the
pairwise rank if the shared part supports both patterns equally. -/
theorem omission_rank (wait : Finset Cell)
    (balanced : hits (early ∩ wait) wanted = hits (early ∩ wait) other) :
    wins (early \ wait) wanted other ↔ wins early wanted other := by
  have h : Disjoint (early \ wait) (early ∩ wait) := sdiff_disjoint.mono_right inter_subset_right
  have hw := split_hits _ _ wanted h
  have ho := split_hits _ _ other h
  rw [sdiff_union_inter] at hw ho
  unfold wins
  omega

end Research.Tissue.EffectOnset
