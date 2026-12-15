import Research.Integrated

/-! LR-0085. Small deterministic observation and continuity tests. -/
open Research.Integrated.Continuity Research.Integrated.Joint
open Research.Temporal.Acquisition

-- A quiet interval of two steps drains two units. Reset would lose three more.
private def tick (s pulse : ℕ) := s - 1 + pulse
private def pulses (i : ℕ) := if i = 0 then 5 else 0
example : run tick 0 pulses 3 = 3 := by decide
example : run tick (run tick 0 pulses 1) (fun j => pulses (1+j)) 2 = 3 := by decide
example : run tick 0 (fun j => pulses (1+j)) 2 = 0 := by decide

example : viable (fun t => t < 86400) (60+540+3000+82800) := by
  intro t ht
  omega

example : ¬ viable (fun t => t < 86400) 86401 :=
  fun h => (Nat.lt_irrefl 86400) (h 86400 (by decide))

example : Research.Temporal.Plasticity.earlyPair (10+3) (10+2+3) 4 :=
  (pause_band 10 3 2 3 4).mpr (by decide)
example : ¬ Research.Temporal.Plasticity.earlyPair (10+3) (10+4+3) 4 :=
  fun h => (by decide : ¬ (3 < 4+3 ∧ 4+3 < 3+4)) ((pause_band 10 3 4 3 4).mp h)

private def passed (i : Fin 5) : Finset ℕ := (Finset.range 6).erase i.val
example : joint (Finset.range 5) passed = ∅ := by decide
example : joint (Finset.range 6) passed = {5} := by decide
example : joint ∅ passed = ∅ := by decide

example : durable {0,1,2} {0} {0,1,2,3} {0,2,3} = ({2} : Finset ℕ) := by decide
example : retentionRate ({1} : Finset ℕ) {1} {1} = none := by decide
example : retentionRate (∅ : Finset ℕ) {1,2} {2,3} = some (1/2) := by
  have hk : (kept (∅ : Finset ℕ) {1,2} {2,3}).card = 1 := by decide
  have ha : (acquired (∅ : Finset ℕ) {1,2}).card = 2 := by decide
  norm_num [retentionRate, hk, ha]
example : (∅ : Finset ℕ).card < ({1,2} : Finset ℕ).card :=
  (Research.Integrated.Exploration.breadth {1,2} ∅).mpr (by decide)
