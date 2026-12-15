module

public import Research.Selectivity.ResponseHistory
public import Research.AESM.StructuralPlasticity

@[expose] public section

/-! LR-0078. Paired external interventions. The symbols for the
experimental arms do not occur in the local adaptation rule. -/
namespace Research.Selectivity.Interventions

open AESM.GrowthEfficiency AESM.StructuralPlasticity ResponseHistory

/-- Fixed candidate and retirement sets. Recomputing either set after
the first operation is a different intervention. -/
theorem order_irrelevant (old born retired : Cells) (different : Disjoint born retired) :
    renew old retired born = (old ∪ born) \ retired := by
  ext i
  have separate : i ∈ born → i ∉ retired := fun h => Finset.disjoint_left.mp different h
  simp [renew]
  tauto

theorem no_free_slot :
    ∃ old retired born : Cells, retired ⊆ old ∧ Disjoint old born ∧
      old.card = 1 ∧ (old ∪ born).card > 1 ∧ (renew old retired born).card = 1 :=
  ⟨{1},{1},{2},by decide⟩

/-- A common outcome scale across four independently switched arms. -/
def interaction (fixed add prune both : ℝ) := (both - prune) - (add - fixed)

theorem decomposition (fixed add prune both : ℝ) :
    both - fixed = (add - fixed) + (prune - fixed) + interaction fixed add prune both := by
  unfold interaction
  ring

theorem no_interaction (fixed add prune both : ℝ) :
    interaction fixed add prune both = 0 ↔ both - add = prune - fixed := by
  unfold interaction
  constructor <;> intro h <;> linarith

theorem same_endpoints :
    interaction 0.5 0.25 0.25 0.5 > 0 ∧ interaction 0.5 0.75 0.75 0.5 < 0 := by
  norm_num [interaction]

/-- At fixed initial membership, gains and losses at an endpoint must
reconcile exactly with changes in strict survival and later recovery. -/
theorem recovery_contrast (x : Cells) (ps qs : List Probe) (p q : Probe) :
    (keep x p).card + (survivors x (qs ++ [q])).card + (recovered x qs q).card =
      (keep x q).card + (survivors x (ps ++ [p])).card + (recovered x ps p).card := by
  have := endpoint_balance x ps p
  have := endpoint_balance x qs q
  omega

theorem same_size_replacement :
    ∃ x y : Cells, x.card = y.card ∧ (x \ y).Nonempty ∧ (y \ x).Nonempty :=
  ⟨{0},{1},by decide⟩

/-- Signal flow solely through messages absent under the cut. Unchanged
queued messages and all other initial state are absorbed by the same f. -/
theorem cut_witness {Signal Result : Type*}
    (f : List Signal → Result) (new : List Signal) (changed : f new ≠ f []) :
    ∃ s, s ∈ new := by
  cases new with
  | nil => exact False.elim (changed rfl)
  | cons s xs => exact ⟨s,by simp⟩

theorem difference_without_selection :
    ∃ intact cut : Probe, intact.a ≠ cut.a ∧ intact.b ≠ cut.b ∧
    selectA intact = selectA cut ∧ selectB intact = selectB cut :=
  ⟨⟨{0},{0}⟩,⟨∅,∅⟩,by decide⟩

theorem cut_ambiguity :
    ∃ full off : Probe, (selectA full).card = (selectA off).card ∧
      Disjoint (selectA full) (selectA off) ∧ (selectA full).Nonempty :=
  ⟨⟨{0},∅⟩,⟨{1},∅⟩,by decide⟩

end Research.Selectivity.Interventions
