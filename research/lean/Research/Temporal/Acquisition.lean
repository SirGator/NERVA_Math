module

public import Mathlib
public import Research.Scaling.Consolidation

@[expose] public section

/-! LR-0075. Outcome sets are external observations of fixed case identities.
These functions do not appear in the local plasticity rule. -/
namespace Research.Temporal.Acquisition

open Research.Scaling.Consolidation
variable {K : Type*} [DecidableEq K]

def acquired (prior post : Finset K) := post \ prior
def kept (prior post later : Finset K) := acquired prior post ∩ later

def retentionRate (prior post later : Finset K) : Option ℚ :=
  if (acquired prior post).card = 0 then none
  else some ((kept prior post later).card / ((acquired prior post).card : ℚ))

theorem undefined_iff (prior post later : Finset K) :
    retentionRate prior post later = none ↔ post ⊆ prior := by
  simp [retentionRate,acquired,Finset.sdiff_eq_empty_iff_subset]

theorem retained_new (prior post later : Finset K) :
    kept prior post later = (post ∩ later) \ prior := by
  ext i
  simp [kept,acquired]
  tauto

theorem survival_bounds (prior post later p : Finset K) (hp : post ⊆ p) (hl : later ⊆ p) :
    (kept prior post later).card ∈ Set.Icc
      ((acquired prior post).card + later.card - p.card)
      (min (acquired prior post).card later.card) :=
  retention _ _ p (Finset.sdiff_subset.trans hp) hl

theorem equal_totals_different_acquisition :
    ∃ prior a b : Finset Bool, a.card = b.card ∧
      (acquired prior a).card = 0 ∧ (acquired prior b).card = 1 :=
  ⟨{true},{true},{false},by decide⟩

theorem paired_excess (treatment control : Finset K) :
    (treatment \ control).card + control.card =
    (control \ treatment).card + treatment.card := by
  have a := Finset.card_sdiff_add_card_inter treatment control
  have b := Finset.card_sdiff_add_card_inter control treatment
  rw [Finset.inter_comm] at b
  omega

/-- Joint success on the same sampling units can vanish at half marginal
success even though both thresholds are passed individually. -/
theorem marginal_only :
    ∃ a b : Finset Bool, 2*a.card ≥ Fintype.card Bool ∧ 2*b.card ≥ Fintype.card Bool ∧
      (a ∩ b).card = 0 := ⟨{true},{false},by decide⟩

end Research.Temporal.Acquisition
