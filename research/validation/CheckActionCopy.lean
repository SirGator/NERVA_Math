import Research.ActionChoice.ActionCopy

open Research.ActionChoice.ActionCopy

example : ∀ u : Bool, (u, (fun (_ : Bool) a => a) u u) =
    (u, (fun (v : Bool) (_ : Bool) => v) u u) := fun _ => rfl

example : effectAt (fun (_ : Bool) a => a) false ∧
    ¬ effectAt (fun (u : Bool) (_ : Bool) => u) false := by
  simp [effectAt]

example : ((if true then 51 else 41) : ℤ) - (if false then 51 else 41) = 10 := by
  have gap := matched_intervention_gap (fun a => if a then 51 else 41) (fun a => if a then 10 else 0)
    41 (by intro a; cases a <;> decide)
  exact gap

example : window (2000 + 100) (2000 + 500) 320 480 := by
  rw [same_origin_window]
  decide

example : ∀ c e, -30 ≤ c → c ≤ 30 → -50 ≤ e → e ≤ 50 →
    window (1000 + c) (1400 + e) 320 480 := by
  rw [robust_window_iff 1000 1400 320 480 30 50 (by decide) (by decide)]
  decide

example : ¬ (∀ c e, -30 ≤ c → c ≤ 30 → -50 ≤ e → e ≤ 50 →
    window (1000 + c) (1401 + e) 320 480) := by
  rw [robust_window_iff 1000 1401 320 480 30 50 (by decide) (by decide)]
  decide

example (c e : ℤ) (hc : -30 ≤ c) (he : e ≤ 50) :
    ¬ window (1000 + 161 + c) (1400 + e) 320 480 :=
  shifted_copy_misses 1000 1400 161 320 480 30 50 (by decide) hc he

private def timingCredit (delta : ℤ) : ℤ :=
  if 1 ≤ delta ∧ delta ≤ 3 then 2 else
  if -3 ≤ delta ∧ delta ≤ -1 then -1 else 0

private def paired : List PairArrival :=
  [⟨some true, true, 0, 2⟩, ⟨some false, false, 10, 13⟩]

example : preference timingCredit paired (fun _ => 0) true = 2 ∧
    preference timingCredit paired (fun _ => 0) false = -2 := by decide

example : preference timingCredit (paired.map PairArrival.flipEffect) (fun _ => 0) true = -2 ∧
    preference timingCredit (paired.map PairArrival.flipEffect) (fun _ => 0) false = 2 := by
  decide

example : preference timingCredit (paired ++ paired.map PairArrival.flipEffect)
    (fun effect => if effect then 1 else 0) true = 1 :=
  crossed_effect_preserves_preference _ _ _ _

example : preference (fun _ => 0) paired (fun _ => 0) true = 0 ∧
    preference timingCredit (paired.map fun pair => { pair with copy := none })
      (fun _ => 0) true = 0 := by decide

example : preference timingCredit (paired.map fun pair => { pair with
      copyTick := pair.copyTick + 8 }) (fun _ => 0) true = 0 := by decide

-- Both effects occur once for this action. Their local arrival intervals differ.
example : preference timingCredit [⟨some true, true, 0, 2⟩, ⟨some true, false, 10, 14⟩]
    (fun _ => 0) true = 2 := by decide

-- First impulses of the signed receptor experiment, in microseconds.
example : (∀ c e, -3 ≤ c → c ≤ 3 → -3 ≤ e → e ≤ 3 →
    window (1175 + c) (1248 + e) 67 79) ∧
    (∀ c e, -3 ≤ c → c ≤ 3 → -3 ≤ e → e ≤ 3 →
      window (1129 + c) (1217 + e) 82 94) := by
  rw [robust_window_iff 1175 1248 67 79 3 3 (by decide) (by decide),
    robust_window_iff 1129 1217 82 94 3 3 (by decide) (by decide)]
  decide

example : ∃ ca ea cb eb : ℤ,
    -4 ≤ ca ∧ ca ≤ 4 ∧ -4 ≤ ea ∧ ea ≤ 4 ∧
      -4 ≤ cb ∧ cb ≤ 4 ∧ -4 ≤ eb ∧ eb ≤ 4 ∧
      (1248 + ea) - (1175 + ca) = (1217 + eb) - (1129 + cb) :=
  ⟨-3, 4, 4, -4, by decide⟩

private noncomputable def localThreshold (θ input firing η : ℝ) : ℝ :=
  if input < 2 ∨ η = 0 then θ else
    max 0.84 (min 1.04 (θ + max (-0.025) (min 0.025 (η * (firing - 4)))))

example (θ input firing η : ℝ) (start : θ ∈ Set.Icc (0.84 : ℝ) 1.04) :
    localThreshold θ input firing η ∈ Set.Icc (0.84 : ℝ) 1.04 := by
  unfold localThreshold
  split
  · exact start
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private noncomputable def switchedRate (θ : ℝ) : ℝ := if θ < 1 then 8 else 0

-- A bounded local rule can oscillate under a discontinuous rate response.
example : localThreshold 0.99 2 (switchedRate 0.99) 0.004 = 1.006 ∧
    localThreshold 1.006 2 (switchedRate 1.006) 0.004 = 0.99 := by
  norm_num [localThreshold, switchedRate, min_def, max_def]
