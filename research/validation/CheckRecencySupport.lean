import Research.ActionChoice.RecencySupport

open Research.ActionChoice.RecencySupport Research.Perception.RelayTransfer

private noncomputable def weights (i : ℕ) : ℝ :=
  if i = 0 then 4 else if i = 1 then 3 else 1

private def familiar : Finset ℕ := {0, 1}
private def alternative : Finset ℕ := {0, 2}

@[local simp] private theorem shared : familiar ∩ alternative = {0} := by decide
@[local simp] private theorem onlyFamiliar : familiar \ alternative = {1} := by decide
@[local simp] private theorem onlyAlternative : alternative \ familiar = {2} := by decide

example : pressure weights familiar = 7 ∧ pressure weights alternative = 5 := by
  norm_num [pressure, weights, familiar, alternative, Finset.sum_insert]

example (baseline : ℝ) :
    exclusive (pressure weights familiar - baseline) (pressure weights alternative - baseline) 2 (1/2) ↔
      (7/2 : ℝ) < baseline ∧ baseline ≤ 9/2 := by
  rw [baseline_interval weights familiar alternative 2 (1/2) baseline (by norm_num)]
  norm_num [pressure, weights]

example : (∀ x y, |x| ≤ 1/2 → |y| ≤ 1/2 →
    2 ≤ pressure weights familiar + x ∧ 2 ≤ pressure weights alternative + y) ∧
    exclusive (pressure weights familiar - pressure weights (familiar ∩ alternative))
      (pressure weights alternative - pressure weights (familiar ∩ alternative)) 2 (1/2) := by
  apply cancellation_restores_cut <;> norm_num [pressure, weights]

example (baseline threshold : ℝ) :
    ¬ exclusive (pressure (fun _ => 1) familiar - baseline)
      (pressure (fun _ => 1) alternative - baseline) threshold 1 := by
  apply no_robust_cut_below_gap _ _ _ 1 _ _ _ (by norm_num) (fun _ => by norm_num)
  norm_num

example : ∃ support : Bool → Finset (Fin 100), (∀ state, (support state).card = 1) ∧
    ∀ readout : Finset (Fin 100) → ℝ, readout (support false) = readout (support true) :=
  sparse_support_collision

example : ∃ a b : Finset (Fin 100), a ≠ b ∧ a.card = 1 ∧ b.card = 1 ∧
    pressure (fun _ => 1) a = pressure (fun _ => 1) b :=
  sparse_pressure_collision
