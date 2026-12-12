import Research.Model.Discovery

/-! Principles for reusing a synthesized loop on a stream of prefixes.
No concrete program or benchmark solution is used here. -/
namespace Research.Coding

variable {S X Y : Type}

def emit (step : S → X → S) (s : S) : List X → List S
  | [] => []
  | x :: xs => step s x :: emit step (step s x) xs

-- The generated loop can produce all nonempty prefix results without
-- repeating its earlier work. The initial register stays fixed.
theorem prefixes (step : S → X → S) (s : S) (xs : List X) :
    emit step s xs = (List.range xs.length).map
      (fun i => (xs.take (i + 1)).foldl step s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [emit, ih, List.length_cons, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def]

-- A single pass with two registers implements sequential composition.
theorem fuse (f : S → X → S) (g : Y → S → Y) (s : S) (y : Y) (xs : List X) :
    (xs.foldl (fun (u, v) x => (f u x, g v (f u x))) (s, y)).2 =
    (emit f s xs).foldl g y := by
  induction xs generalizing s y with
  | nil => rfl
  | cons x xs ih => exact ih _ _

-- A repair consistent with the enlarged history must change a contradicted
-- implementation while preserving all previously correct observations.
theorem repair (old new : X → Y) (evidence : List (X × Y)) (q : X) (observed : Y)
    (contradiction : old q ≠ observed)
    (replay : ∀ p ∈ (q, observed) :: evidence, new p.1 = p.2) :
    old ≠ new ∧ ∀ p ∈ evidence, new p.1 = p.2 := by
  have corrected : new q = observed := replay _ List.mem_cons_self
  exact ⟨fun h => contradiction (h ▸ corrected), fun p hp => replay p (List.mem_cons_of_mem _ hp)⟩

end Research.Coding
