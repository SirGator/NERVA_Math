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
