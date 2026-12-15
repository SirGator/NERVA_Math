module

public import Research.Selectivity.ResponseHistory
public import Research.Scaling.Consolidation

@[expose] public section

/-! LR-0078. Matched base, zoom and translation probes. Fresh capture
dates alone do not ensure novel effective inputs. -/
namespace Research.Selectivity.Transfer

open AESM.GrowthEfficiency ResponseHistory

def unchanged (anchor : Cells) (zoom move : Probe) := keep (keep anchor zoom) move

theorem both_variants (anchor : Cells) (zoom move : Probe) :
    unchanged anchor zoom move = keep anchor zoom ∩ keep anchor move := by
  ext i
  simp [unchanged,keep]
  tauto

theorem transfer_bounds (anchor : Cells) (zoom move : Probe) :
    (unchanged anchor zoom move).card ∈ Set.Icc
      ((keep anchor zoom).card + (keep anchor move).card - anchor.card)
      (min (keep anchor zoom).card (keep anchor move).card) := by
  rw [both_variants]
  exact Scaling.Consolidation.retention _ _ _ Finset.inter_subset_left Finset.inter_subset_left

theorem separate_success :
    ∃ (x : Cells) (zoom move : Probe), (keep x zoom).card = 1 ∧
      (keep x move).card = 1 ∧ unchanged x zoom move = ∅ :=
  ⟨{0,1},⟨{0},∅⟩,⟨{1},∅⟩,by decide⟩

/-- The state parameter includes queues, traces and randomness. -/
theorem repeated_input {Input State Output : Type*}
    (run : State → Input → Output) (s : State) {a b : Input} (same : a = b) :
    run s a = run s b := congrArg (run s) same

/-- A changed scene can leave the set of discriminating identities
unchanged even when the raw population response changes. -/
theorem stable_contrast :
    ∃ p q : Probe, p.a ≠ q.a ∧ p.b ≠ q.b ∧
      selectA p = selectA q ∧ (selectA p).Nonempty ∧
      selectB p = selectB q ∧ (selectB p).Nonempty :=
  ⟨⟨{1},{2}⟩,⟨{0,1},{0,2}⟩,by decide⟩

end Research.Selectivity.Transfer
