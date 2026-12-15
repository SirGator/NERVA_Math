module

public import Research.Ladder.Controls

@[expose] public section

namespace Research.Integrated.Exploration

open Finset

/-- An observer counts distinct functions, ignoring repeated actions.
An arm pair is matched on both seeds and observation opportunity. -/
theorem breadth (live frozen : Finset ℕ) :
    frozen.card < live.card ↔ (frozen \ live).card < (live \ frozen).card :=
  Ladder.Controls.paired_gain live frozen

theorem aggregate_balance {K : Type*} (pairs : Finset K) (live frozen : K → Finset ℕ) :
    (∑ k ∈ pairs, (live k).card) + (∑ k ∈ pairs, (frozen k \ live k).card) =
      (∑ k ∈ pairs, (frozen k).card) + (∑ k ∈ pairs, (live k \ frozen k).card) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have := Temporal.Acquisition.paired_excess (live k) (frozen k)
  omega

theorem pooled_mirage :
    ∃ live frozen : Bool → Finset ℕ, (∀ k, (live k).card = (frozen k).card) ∧
      (univ.biUnion frozen).card < (univ.biUnion live).card :=
  ⟨fun b => if b then {0} else {1},fun _ => {0},by decide⟩

/-- Matching each marginal seed distribution separately can leave no
matched sessions even in a balanced two-by-two design. -/
theorem crossed_seeds :
    ∃ live frozen : Finset (Bool × Bool), live.image Prod.fst = frozen.image Prod.fst ∧
      live.image Prod.snd = frozen.image Prod.snd ∧ live ∩ frozen = ∅ :=
  ⟨{(true,true),(false,false)},{(false,true),(true,false)},by decide⟩

end Research.Integrated.Exploration
