import Research.ActionChoice.AbsentEvidence

open Research.ActionChoice ArrivalLearning AbsentEvidence

example : (eligible 20_000 (fun i => 20_200 + 64_000 * i) 24).card = 23 :=
  eligible_of_spaced _ _ _ (by intro i _; omega)

example : (eligible 20_000 (fun _ => 20_200) 1).card = 0 := by decide

example : evidence 0.030 0.022 (tally true [some true, none, some false]) =
    evidence 0.030 0.022 (tally true [some true, some false]) :=
  insert_missing _ _ _ [some true] [some false] 1

example : evidence 0.030 0.022 ⟨6, 0, 18⟩ - absence 0.030 0.022 ⟨6, 0, 18⟩ = 0.396 := by
  rw [penalty_gap]
  norm_num

example : evidence 0.030 0.022 ⟨6, 18, 0⟩ = absence 0.030 0.022 ⟨6, 18, 0⟩ := by
  norm_num [evidence, absence]

example : 0 < evidence 0.030 0.022 ⟨6, 0, 17⟩ ∧ absence 0.030 0.022 ⟨6, 0, 17⟩ < 0 :=
  one_pending _ (Or.inr rfl)

example : 0 < evidence 0.030 0.022 ⟨5, 0, 18⟩ ∧ absence 0.030 0.022 ⟨5, 0, 18⟩ < 0 :=
  one_pending _ (Or.inl rfl)

example : 0.050 ≤ 0.005 + evidence 0.030 0 (tally true [some true, some false, some true, some false]) :=
  (alternating_both_ready true).1

-- The additive counts above do not determine the clipped endpoint.
example : weight (3 / 4) (3 / 4) [0.030, -0.022] ≠
    weight (3 / 4) (3 / 4) [-0.022, 0.030] := by
  rw [same_counts_different_weight.1, same_counts_different_weight.2]
  norm_num
