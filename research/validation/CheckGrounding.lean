import Research.Model.Grounding

/-! Synthetic controls only. All answers and worlds below are evaluation fixtures. -/
namespace Research.Grounding.Check
open Finset

-- Two orientations, repeated twice each. Every tile mean is 127.
def pixels (i : Nat) : List Nat := if i % 2 = 0 then [255, 0] else [0, 255]
def goal (i : Nat) : List Nat := [i % 2, 2]

example : pixels 0 ≠ pixels 1 ∧ meanTile (pixels 0) = meanTile (pixels 1) := by decide
example : ceiling (range 4) pixels goal = 4 := by decide
example : ceiling (range 4) (meanTile ∘ pixels) goal = 2 := by decide
-- An unbalanced sample can exceed 50% even when all observations collapse.
example : ceiling (range 5) (meanTile ∘ pixels) goal = 3 := by decide
example : ceiling (range 0) pixels goal = 0 := by decide
example : hits (range 4) pixels goal (fun _ => []) = 0 := by decide

example (read : Nat → Nat → List Nat) :
    (∑ seed ∈ range 10, hits (range 4) (meanTile ∘ pixels) goal (read seed)) ≤ 20 := by
  apply (paired_seeds_bound _ _ _ _ _).trans
  decide

-- Only a trial that varies the key while preserving the original context
-- can distinguish these two candidate explanations of a changed display.
def effect (keyDriven : Bool) (probe : Bool × Bool) :=
  if keyDriven then probe.2 else probe.1

def demonstrations := [(false, false), (true, true)]
def crossed := demonstrations ++ [(false, true)]

example : ¬∃ read : List Bool → Bool,
    ∀ w, read (demonstrations.map (effect w)) = w := by
  rw [intervention_criterion effect demonstrations (fun w => w)]
  intro split
  have contra := split true false (by decide)
  simp [demonstrations, effect] at contra

example : ∃ read : List Bool → Bool, ∀ w, read (crossed.map (effect w)) = w := by
  rw [intervention_criterion effect crossed (fun w => w)]
  intro a b diff
  refine ⟨(false, true), by decide, ?_⟩
  simpa [effect] using diff

-- The same initial screen need not force the same *second* physical event.
def feedback (world : Bool) (keys : List Bool) := world && !keys.isEmpty
def emit (s : Unit) (v : Bool) := (s, v)

example : dialogue emit () (feedback true) 1 = dialogue emit () (feedback false) 1 ∧
    (dialogue emit () (feedback true) 2).2 ≠ (dialogue emit () (feedback false) 2).2 := by
  decide

-- A fresh context with exactly the same two-key sequence is untested.
example (predict : List ((Bool × List Nat) × Bool) → (Bool × List Nat) → Bool) :
    ∃ world : Bool × List Nat → Bool,
      let train := [(false, [0, 1]), (true, [0])]
      predict (train.zip (train.map world)) (true, [0, 1]) ≠ world (true, [0, 1]) :=
  no_unrestricted_transfer _ _ (by decide) true false (by decide) predict

end Research.Grounding.Check
