import Research.LocalDynamics

open Research Research.LocalDynamics LocalDynamics.Budget

-- LR-0084. Exact real arithmetic at source boundaries.
noncomputable section

private def signedRow : Tissue.Field Bool := fun i => if i then 2 else -1
private def reserved : Tissue.Field Bool := fun _ => 1/2

example : mass signedRow = 3 := by norm_num [mass,signedRow,Fintype.sum_bool]
example : Legal signedRow reserved 2 := by
  constructor
  · intro i; norm_num [reserved]
  · intro i; cases i <;> norm_num [signedRow,reserved]
  · norm_num [Tissue.rowTotal,reserved,Fintype.sum_bool]
example : shrink 2 reserved signedRow true = 5/4 ∧
    shrink 2 reserved signedRow false = -(3/4) := by
  norm_num [shrink,Tissue.project,Tissue.rowTotal,rest,reserved,signedRow,Fintype.sum_bool]
example : shrink 2 (fun _ => 0) signedRow true = 4/3 ∧
    shrink 2 (fun _ => 0) signedRow false = -(2/3) := by
  norm_num [shrink,Tissue.project,Tissue.rowTotal,rest,signedRow,Fintype.sum_bool]
example : shrink 3 reserved signedRow = signedRow :=
  identity _ _ (by norm_num [mass,signedRow,Fintype.sum_bool])
example : shrink 0 (fun _ => 0) signedRow = fun _ => 0 :=
  zero_budget (no_reserve _ le_rfl)
example : ¬∃ w, (∀ i, reserved i ≤ |w i|) ∧ mass w ≤ 3/4 :=
  impossible _ (by norm_num [reserved,Tissue.rowTotal,Fintype.sum_bool])
example : held signedRow (fun _ => 3/2) false = 1 := by norm_num [held,signedRow]
example : held (fun _ : Unit => 0) (fun _ => 1) () = 0 := by norm_num [held]
example (w : Tissue.Field (Fin 0)) : shrink 0 (fun _ => 0) w = w :=
  identity _ _ (by simp [mass])

-- The thresholds at a boundary of the neutral band remain unchanged.
example : Homeostasis.adjust 0 2 0.25 0.75 0.2 0.1 1 0.75 = 1 := by
  norm_num [Homeostasis.adjust,max_def,min_def]
example : Homeostasis.adjust 0 2 0.25 0.75 0.2 0.1 1 0 = 0.9 := by
  norm_num [Homeostasis.adjust,max_def,min_def]
example : Homeostasis.adjust 0 2 0.25 0.75 0.2 0.1 1.99 1 = 2 := by
  norm_num [Homeostasis.adjust,max_def,min_def]

example : Temporal.Plasticity.earlyPair 1500 3500 3500 ∧
    ¬ Temporal.Plasticity.earlyPair 1500 3500 2000 := by
  unfold Temporal.Plasticity.earlyPair
  decide
example : Association.trace 1 0 1 20 = 0 := by rw [Association.acquisition]; norm_num
example : Association.trace 0 1 0 1 = 0 := by rw [Association.retention]; norm_num
example : Dendrites.paired true true ∧ ¬Dendrites.paired true false := by
  simp [Dendrites.pair_detector]
example : Replay.strengthen 0 0.2 0.82 5 = 0.82 := by
  rw [Replay.accumulated (by norm_num) (by norm_num)]; norm_num [min_def]
example : ¬ (∀ x y, |x-(1.2:ℝ)| ≤ 0.1 → |y-1| ≤ 0.1 → Relay.passes 1 x y) := by
  rw [Relay.robust_iff (by norm_num)]; norm_num
example : ∀ x y, |x-(1.21:ℝ)| ≤ 0.1 → |y-1| ≤ 0.1 → Relay.passes 1 x y := by
  rw [Relay.robust_iff (by norm_num)]; norm_num
example : ¬ (∀ y : ℝ, |y-2| ≤ 1 → 1 < |y-0|) := by
  rw [Motor.robust_detection (by norm_num) (by norm_num)]; norm_num
example : ∀ y : ℝ, |y-2.1| ≤ 1 → 1 < |y-0| := by
  rw [Motor.robust_detection (by norm_num) (by norm_num)]; norm_num
example : Habituation.drive 1 (Association.trace 0.5 0 1 4) = 1/16 := by
  rw [Habituation.repeated]; norm_num
example : Exploration.visited (fun _ => true) 4 = {true} := by decide
example : Exploration.visited (fun n => decide (n = 0)) 2 = Finset.univ := by decide

end
