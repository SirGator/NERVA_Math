import Research.ActionChoice

/-! LR-0086. Exact examples. All coefficients are rational numbers
inside real arithmetic. The Rust host uses single-precision floats. -/
open Research.ActionChoice
open Dendrite Current

example : update false 1 0 = 1 := rfl
example : update true 0 1 = 1/8 := by norm_num [update]
example : update true 1 0 = 7/8 := by norm_num [update]
example : repeatUpdates 0 1 [true,false,true] = 49/64 := by
  norm_num [repeatUpdates,update]
example : repeatUpdates 1 0 [true,true] = 15/64 := by
  norm_num [repeatUpdates,update]
example : missing 1 0 = 1 ∧ novel 1 0 = 0 := by norm_num [missing,novel]
example : missing 0 1 = 0 ∧ novel 0 1 = 1 := by norm_num [missing,novel]
example : adapt true (adapt true (adapt true 0)) = 37/16 := by norm_num [adapt]
example : adapt false 4 = 3 := by norm_num [adapt]

-- No copy gates off both input sums. Old inhibition persists.
example : Slow.next 1 0 = 7/8 := by norm_num [Slow.next,Research.LocalDynamics.Association.mix,sat]
example : Slow.total 0 1 0 0 = -1.4 := by rw [Slow.effective]; norm_num [sat]
example : Slow.total 1 0 0 0 = -0.12 := by rw [Slow.effective]; norm_num [sat]
example : Slow.total 1 0 0 1 = -0.645 := by rw [Slow.effective]; norm_num [sat]
example : Slow.total 1 0 1 0 = 0 := by rw [Slow.effective]; norm_num [sat]
example : Slow.total 1 0 16 0 > 0 := by rw [Slow.effective]; norm_num [sat]
example : Slow.total 1 0 1 1 = -0.525 := by rw [Slow.effective]; norm_num [sat]
example : Slow.total 1 0 0 16 < Slow.total 1 0 1 17 := (Slow.rotation_reversal _ _).2

example : Controls.share 0 0 = none := rfl
example : Gates.fewerBlocks 108 120 := (Gates.block_threshold _ _).mpr (by decide)
example : ¬ Gates.fewerBlocks 109 120 := by rw [Gates.block_threshold]; decide

-- Only the inner graph is counted by fractionEdges.
example : Pilot.peripheral = 560 := by decide
example : Pilot.fractionEdges 242 = 57 := by decide
example : Pilot.fractionEdges 1010 = 995 := by decide
example : Pilot.fractionEdges 4082 = 16272 := by decide
example : Pilot.fractionEdges 16370 = 261740 := by decide
example : Pilot.fractionEdges 65522 = 4193408 := by decide
example : 65522*64 + Pilot.peripheral = 4193968 := by decide
example : 7*(242+1) = 1701 := by decide
example : (195/100:ℚ)/2 < 1 := by norm_num
example : 864000 * 100000 = 24 * 3600 * 1000000 := by decide

-- Below the background limit, two capped inner arrivals cannot suffice.
example : 2*(0.44:ℝ) + 0.119 < 1 := by norm_num
example : (242*64:ℕ)/3 = 5162 := by decide
example : 3*(0.44:ℝ) > 1 := by norm_num
example : ((Finset.powersetCard 4 (Finset.range 6)).filter
    (fun s => 3 ≤ (s ∩ Finset.range 3).card)).card = 3 := by decide
