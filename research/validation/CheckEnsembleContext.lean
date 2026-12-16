import Research.Perception.EnsembleCompetition
import Research.Perception.ContextRouting

open Research.Perception.EnsembleCompetition
open Research.Perception.ContextRouting
open Research.Selectivity.LocalCompetition

-- A common gain restores the two responses but does not choose between them.
example : (1 / 2 : ℝ) < 1 ∧ 1 ≤ 3 * (1 / 2 : ℝ) ∧
    ¬ splitAt (3 * (1 / 2)) (3 * (1 / 2)) (3 * (1 / 2)) (3 * (1 / 2)) 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact shared_gain_fails (by norm_num) (by norm_num)

example : ¬ selective (0.4 : ℝ) (0.2 : ℝ) 0.8 :=
  silence_rejected (by norm_num)

-- Both inputs still excite the two exclusive afferents. Redistribution
-- changes the preferred combination without adding a contact.
example : let w : ℝ × ℝ := (0.5, 0.5)
    let active : ℝ × ℝ := (1, 0.4)
    let updated := redistribute w 0.25
    updated.1 + updated.2 = 1 ∧
    ¬ selective (drive w active 0.25) (drive w active.swap 0.25) 1 ∧
    selective (drive updated active 0.25) (drive updated active.swap 0.25) 1 := by
  norm_num [redistribute, drive, Prod.swap, selective]

example : drive (redistribute (0.5, 0.5) 0.25) (0.75, 0.75) 0.1 =
    drive (0.5, 0.5) (0.75, 0.75) 0.1 :=
  identical_afferents ..

example : (∃ θ, splitAt
    (drive (redistribute (0.5, 0.5) 0.25) (1, 0.4) 0.25)
    (drive (redistribute (0.5, 0.5) 0.25) (0.4, 1) 0.25)
    (drive (redistribute (0.5, 0.5) 0.25) (1, 0.4) 0.49)
    (drive (redistribute (0.5, 0.5) 0.25) (0.4, 1) 0.49) θ) := by
  refine (two_presentations (0.5, 0.5) (1, 0.4) 0.25 0.25 0.49).mpr ?_
  norm_num

-- Positive individual margins still do not provide a threshold shared by
-- both presentations when the common drive changes too much.
example : ¬ ∃ θ, splitAt
    (drive (redistribute (0.5, 0.5) 0.25) (1, 0.4) 0.25)
    (drive (redistribute (0.5, 0.5) 0.25) (0.4, 1) 0.25)
    (drive (redistribute (0.5, 0.5) 0.25) (1, 0.4) 0.56)
    (drive (redistribute (0.5, 0.5) 0.25) (0.4, 1) 0.56) θ := by
  intro h
  have limit := (two_presentations (0.5, 0.5) (1, 0.4) 0.25 0.25 0.56).mp h
  norm_num at limit

example (step : ℕ → Unit → Bool) : step (2 % 2) () = step (4 % 2) () :=
  same_encoded_state (· % 2) step (a := 2) (b := 4) rfl rfl

example : hebb 0.2 0.45 0 1 = 0.2 :=
  no_unpaired_update 0.2 0.45 0 1 (Or.inl rfl)

example : hebb 0.2 0.45 1 0 = 0.2 :=
  no_unpaired_update 0.2 0.45 1 0 (Or.inr rfl)

example :
    contextSplit 0.5 0.5 (hebb 0.2 0.45 1 1) (hebb 0.2 0.45 1 1) 1 1 1 ∧
    ¬ contextSplit 0.5 0.5 0.2 0.2 1 1 1 := by
  exact paired_suffices (by norm_num) (by norm_num [hebb]) (by norm_num)

example :
    ¬ contextSplit 0.5 0.5 0 0.65 1 1 1 ∧ selective (0.5 + 0.65 * 1) 0.5 1 := by
  apply cut_left (wL := 0.65) (aL := 1)
  norm_num [contextSplit, splitAt, selective]

-- Overlap that silences the context activity defeats even acquired weights.
example : ¬ contextSplit 0.5 0.5 0.65 0.65 0 0 1 := by
  norm_num [routed_iff]
