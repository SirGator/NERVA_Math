import Research.Conditioning

/-! LR-0087. Exact small models. Generated empirical arithmetic is
kept separate from these examples in CheckContextData.lean. -/
open Research.Conditioning
open Branch Timescales Context
open Research.LocalDynamics.Association

example : rest 0 = 1 := by norm_num [rest]
example : rest (1/4) = 1/2 := by norm_num [rest]
example : rest 1 = 1/5 := by norm_num [rest]
example : rest 100 > 0 := by norm_num [rest]
example : Branch.read (write 0 ⟨0,0⟩) = 5/16 := by norm_num [Branch.read,write,mix,rest]
example : Branch.read (write 1 ⟨0,0⟩) = 1/16 := by norm_num [Branch.read,write,mix,rest]
example : Branch.read (write 1 ⟨1,1⟩) = 3/4 := by norm_num [Branch.read,write,mix,rest]
example : Branch.read (idle ⟨1,1⟩) = 7/8 := by norm_num [Branch.read,idle]
example : Branch.read (pause ⟨1,1⟩ 0) = 1 := by norm_num [Branch.read,pause]
example : Branch.read (pause ⟨1,1⟩ 2) = 25/32 := by norm_num [Branch.read,pause]
example : Branch.read (leakPause ⟨1,1⟩ 1) = 27/32 := by norm_num [Branch.read,leakPause]
example : Branch.read (train ⟨0,0⟩ 0 2) = 63/128 := by
  rw [uniform_start]
  norm_num [rest,carry]
example : 1/2 < Branch.read (pause ⟨1,1⟩ 20) := by
  rw [pause_formula]
  norm_num
example : (tick (fun _ => ⟨1,1⟩) (some true) 1 false).slow = 1 := by
  norm_num [tick,idle]
example : (tick (fun _ => ⟨1,1⟩) (some true) 1 true).slow = 9/10 := by
  norm_num [tick,write,mix,rest]
example : Motor.novelty ⟨0,1⟩ (1/2) = 1/6 := by norm_num [Motor.novelty,Branch.read,rest]
example : Branch.read (write (1/2) ⟨0,1⟩) - Branch.read ⟨0,1⟩ = 1/24 := by
  rw [read_delta]
  norm_num [rest]

-- Geometry of the three disjoint laboratory cues.
example : (0.85:ℝ) + 1/20 < 64/71 := by norm_num
example : (7:ℝ)/64 + 1/20 < 0.85 := by norm_num
example : 3*64 + 7 ≤ 16*16 := by decide
example : 3 ≤ 16 := by decide
example : Motor.current (-0.4) 0 0 4 1 = -3.12 := by norm_num [Motor.current]
example : Motor.current 0.4 1 1 0 0 = 0.65 := by norm_num [Motor.current]
example : Motor.current 0 0 0 0 (1/2) - Motor.current 0 0 0 0 (1/4) = -1/2 := by
  rw [Motor.substituted_read]
  norm_num

-- Deterministic competitor with a unit penalty.
example : Competition.lead (2/5) 1 0 1 > 0 := by
  rw [Competition.repeated_lead]
  norm_num [rest,carry]
example : Competition.lead (2/5) 1 0 2 < 0 := by
  rw [Competition.repeated_lead]
  norm_num [rest,carry]
example : (∀ n, 0 < Competition.lead 1 1 0 n) :=
  fun n => by
    simpa [rest] using Competition.no_release_at_limit (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤0) n
example : Recurrence.repeats (fun i : ℕ => i%2) 0 2 := by
  refine ⟨by decide,fun t => ?_⟩
  dsimp
  omega

-- Finite response and resource budgets.
example : 16*16/3 = 85 := by decide
example : 12*16/3 = 64 := by decide
example : (16*16 - 240*2 : ℕ) = 0 := by decide
example : 240*16 = 1920*2 := by decide
example : Allocation.eligible (fun _ : Fin 4 => 2) 3 = ∅ := by decide
example : (Allocation.eligible (fun i : Fin 4 => if i.val < 2 then 4 else 0) 3).card = 2 := by
  decide
example : 2*(0.394:ℝ) + 0.00000001281 < 1 := by norm_num
example : Balance.net 9 10 < 0 := by norm_num [Balance.net]
example : Resources.cost 1 1 1 10 20 5 = 35 := by norm_num [Resources.cost]
example : Regions.density 256 8 = Regions.density 1024 32 := by norm_num [Regions.density]
example : (5/100:ℚ) ≤ (132:ℚ)/240 - 120/240 :=
  (Evidence.tick_gate 132 120).mpr (by decide)
example : ¬ ((5/100:ℚ) ≤ (131:ℚ)/240 - 120/240) :=
  fun h => (by decide : ¬120 + 12 ≤ 131) ((Evidence.tick_gate 131 120).mp h)
example : (228:ℚ)/240 = 95/100 := by norm_num

-- RGB intervals before normalization in the offset control.
example : Offset.floorCos 165 255 = 187/205 := by norm_num [Offset.floorCos]
example : Offset.floorCos 24 114 < 0.85 := by norm_num [Offset.floorCos]
example : 0.85 ≤ Offset.floorCos 114 204 := by norm_num [Offset.floorCos]
example : Offset.floorCos 113 203 < 0.85 := by norm_num [Offset.floorCos]
example : (16:ℝ)*24/255*0.8*1.8 > 1.95 := by norm_num
