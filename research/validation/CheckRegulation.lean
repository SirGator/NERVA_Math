import Research.Regulation

/-! LR-0079. Small decidable boundary cases have no dependence on the
other two repositories. Cell IDs are the zero-based bit positions. -/
open Research.AESM.GrowthEfficiency Research.Regulation
open MaskReadout PatternSeparation LocalAccounts PathEconomy Sequence

-- A and B have one shared and two exclusive cells.
example : probe 4 3 6 = Probe.mk {0,1} {1,2} := by
  unfold probe
  congr 1
example : pop (3 &&& 6) 4 = 1 ∧ pop (3 ||| 6) 4 = 3 := by decide
example : score 4 3 6 = 2/3 := by norm_num [score,ready,pop, Nat.testBit]
example : score 3 1 2 = 1 := by rw [decoded_score]; exact (perfect _).mpr (by decide)
example : overlap (probe 0 0 0) = none := (absent _).mpr (by decide)
example : score 3 1 0 = 0 := by simp [score, show ¬ ready 3 1 0 by decide]
example : score 3 7 7 = 0 := by
  rw [decoded_score,ratio (by decide),show exclusiveCount (probe 3 7 7) = 0 by decide]
  simp
example : pop (2^31) 32 = 1 := by decide
example : effective (probe 4 3 6) < 3/4 := by
  have no : ¬ (3:ℕ) * unionSize (probe 4 3 6) ≤ exclusiveCount (probe 4 3 6) * 4 := by decide
  have x := mt (threshold_test (p:=probe 4 3 6) (num:=3) (den:=4)
    (by decide) (by decide)).mp no
  norm_num at x
  exact x
example : unionSize (probe 5 3 6) + pop 24 5 ≤ 5 :=
  excluded_ports (by decide)
example : effective (probe 10 511 1022) ≤ 1/5 :=
  saturation_limit (n:=10) (by decide) (by decide) (by decide) (by decide)

-- Charge atomically, including at the boundary and after clipping.
example : accept 64 58 29 54 10 = 10 ∧ remaining 64 58 29 54 10 = 0 := by decide
example : accept 64 58 29 55 10 = 0 ∧ remaining 64 58 29 55 10 = 9 := by decide
example : remaining 0 0 0 1 0 = 0 := by decide
example : perSuccess 42 0 = none := rfl
example : perSuccess 42 6 = some 7 := by norm_num [perSuccess]
example : Inhibition.Thins (probe 3 5 6) (probe 3 1 2) := by unfold Inhibition.Thins; decide
example : ¬ Inhibition.Thins (probe 3 1 2) (probe 3 5 6) := by unfold Inhibition.Thins; decide
