import Research.AESM.ConductionSymmetry

open Research.AESM.ConductionPlasticity
open Research.AESM.ConductionSymmetry

example : suggestion 800 1200 1000 40 400 440 = 1040 := by decide

example : suggestion 800 1200 1000 40 440 400 = 960 := by decide

example : Nat.dist (suggestion 800 1200 1000 40 400 440)
    (suggestion 800 1200 1000 40 400 440) = 0 := by decide

example : Nat.dist (suggestion 0 1080 1000 80 0 80)
    (suggestion 0 1080 1000 80 80 0) = 160 :=
  opposing_full_steps (by decide)

example (x y : ℕ → ℕ) (start : x 0 = y 0)
    (left : ∀ i, x (i + 1) ≤ x i + 40 ∧ x i ≤ x (i + 1) + 40)
    (right : ∀ i, y (i + 1) ≤ y i + 40 ∧ y i ≤ y (i + 1) + 40) :
    Nat.dist (x 2) (y 2) ≤ 160 := by
  simpa [start] using pair_windows x y (fun _ => 40) (fun _ => 40) left right 2

example (x y : ℕ → ℕ) (a : ℕ → ℕ × ℕ)
    (left : follows (fun d v => suggestion 800 1200 d 40 v.1 v.2) a x)
    (right : follows (fun d v => suggestion 800 1200 d 40 v.1 v.2) a y)
    (start : x 0 = y 0) : x 64 = y 64 :=
  equal_suggestions 800 1200 40 x y a a left right start 64 (fun _ _ => rfl)
