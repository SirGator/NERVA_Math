import Research.ActionChoice.RecencyLatency

open Research.ActionChoice.RecencyLatency

-- Both faster vertical ports need delay before left can win by 50 µs.
example : (19_161 : ℕ) + 50 - 19_001 = 210 ∧ 19_161 + 50 - 19_081 = 130 := by
  decide

-- A net step of 60 µs covers a 210 µs burden after four confirmations.
example : horizon 160 0 50 60 = 4 ∧
    wins 50 43_000 (some 19_161) (some (19_001 + load 250 60 4)) := by
  constructor
  · decide
  · exact (recency_switch (fast := 19_001) (slow := 19_161) (gap := 160) (otherBound := 0)
      (lead := 50) (cap := 250) (gain := 60) (count := 4) (otherPenalty := 0) (deadline := 43_000)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1

-- The alternate loses its required lead at a cap of 200 µs.
example : ¬ wins 50 43_000 (some 19_161) (some (19_001 + 200)) := by
  norm_num [wins]

-- Delay changes the time of a vote without removing it from the read window.
example :
    wins 50 43_000 (some 19_001) (some 19_161) ∧
      wins 50 43_000 (some 19_161) (some 35_001) ∧
      wins 50 43_000 (some 35_001) none := by
  norm_num [wins]

-- Alternating a pair's only eligible port also induces alternation with zero delay.
example : wins 50 43_000 (some 19_001) none ∧ wins 50 43_000 (some 19_081) none := by
  norm_num [wins]

example (last port : Fin 4) : fastVote last port ≤ 43_000 := by
  fin_cases last <;> fin_cases port <;> decide

example : alternatingPose 20 = (2, 2) ∧ alternatingPose 21 = (2, 1) := by
  decide
