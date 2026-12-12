import Research.Model.Discovery
import Research.Model.FrozenCode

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

namespace Research.Generated

-- Reference instrument. Append a single-item window and extend every
-- previous suffix. Collect those lists at every possible right endpoint.
def extendAll (sums : List Int) (x : Int) := x :: sums.map (x + ·)
def endings (xs : List Int) := xs.foldl extendAll []
def windows (xs : List Int) := (Research.Coding.emit extendAll [] xs).flatten

theorem endings_append (xs : List Int) (x : Int) :
    endings (xs ++ [x]) = x :: (endings xs).map (x + ·) := by
  simp [endings, List.foldl_append, extendAll]

theorem windows_append (xs : List Int) (x : Int) :
    windows (xs ++ [x]) = windows xs ++ endings (xs ++ [x]) := by
  have aux (s : List Int) :
      Research.Coding.emit extendAll s (xs ++ [x]) =
      Research.Coding.emit extendAll s xs ++ [(xs ++ [x]).foldl extendAll s] := by
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih => simp [Research.Coding.emit, ih]
  simp [windows, aux, endings]

theorem trace_append (step : Int → Int → Int) (s : Int) (xs : List Int) (x : Int) :
    trace step s (xs ++ [x]) = trace step s xs ++ [(xs ++ [x]).foldl step s] := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [trace, ih]

theorem reduce_append (step : Int → Int → Int) (xs : List Int) (x y : Int)
    (h : reduce step xs = some y) :
    reduce step (xs ++ [x]) = some (step y x) := by
  cases xs with
  | nil => contradiction
  | cons z zs =>
    have eq := Option.some.inj h
    simp [reduce, List.foldl_append, List.foldl_cons] at *
    rw [eq]

structure Bounds (xs : List Int) (lo hi : Int) : Prop where
  lower : lo ∈ xs
  upper : hi ∈ xs
  between : ∀ z ∈ xs, lo ≤ z ∧ z ≤ hi

theorem next_ends {xs : List Int} {lo hi : Int} (h : Bounds xs lo hi) (x : Int) :
    Bounds (extendAll xs x) (step1 lo x) (step0 hi x) := by
  constructor
  · simp only [extendAll, step1, List.mem_cons, List.mem_map]
    split
    · exact Or.inl (by omega)
    · exact Or.inr ⟨lo, h.lower, rfl⟩
  · simp only [extendAll, step0, List.mem_cons, List.mem_map]
    split
    · exact Or.inr ⟨hi, h.upper, rfl⟩
    · exact Or.inl (by omega)
  · intro z hz
    simp only [extendAll, List.mem_cons, List.mem_map] at hz
    unfold step1 step0
    rcases hz with rfl | ⟨v, hv, rfl⟩
    · split <;> split <;> omega
    · have := h.between v hv
      split <;> split <;> omega

theorem merge_bounds {xs ys : List Int} {a b c d : Int}
    (h : Bounds xs a b) (k : Bounds ys c d) :
    Bounds (xs ++ ys) (step3 a c) (step2 b d) := by
  constructor
  · unfold step3
    split
    · exact List.mem_append_left _ h.lower
    · exact List.mem_append_right _ k.lower
  · unfold step2
    split
    · exact List.mem_append_right _ k.upper
    · exact List.mem_append_left _ h.upper
  · intro z hz
    unfold step3 step2
    rcases List.mem_append.mp hz with hz | hz
    · have := h.between z hz
      split <;> split <;> omega
    · have := k.between z hz
      split <;> split <;> omega

theorem register_bounds (xs : List Int) (ne : xs ≠ []) :
    Bounds (endings xs) (xs.foldl step1 0) (xs.foldl step0 0) ∧
    ∃ lo hi, solve3 xs = some lo ∧ solve2 xs = some hi ∧ Bounds (windows xs) lo hi := by
  induction xs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ys x ih =>
    by_cases empty : ys = []
    · subst ys
      have b : Bounds [x] x x := ⟨by simp, by simp, by simp⟩
      refine ⟨?_, x, x, ?_, ?_, ?_⟩
      · simpa [endings, extendAll, step1, step0] using b
      · simp [solve3, trace, reduce, step1, step3]
      · simp [solve2, trace, reduce, step0, step2]
      · exact b
    obtain ⟨old, lo, hi, low, high, both⟩ := ih empty
    have h : Bounds (endings (ys ++ [x]))
        ((ys ++ [x]).foldl step1 0) ((ys ++ [x]).foldl step0 0) := by
      simpa [endings, List.foldl_append] using next_ends old x
    refine ⟨h, step3 lo ((ys ++ [x]).foldl step1 0), step2 hi ((ys ++ [x]).foldl step0 0), ?_, ?_, ?_⟩
    · unfold solve3
      rw [trace_append]
      exact reduce_append _ _ _ _ low
    · unfold solve2
      rw [trace_append]
      exact reduce_append _ _ _ _ high
    · rw [windows_append]
      exact merge_bounds both h

-- The two suffix programs, two window programs and combined spread
-- implement the reference instrument on arbitrary lists of integers.
theorem all_modules (xs : List Int) (ne : xs ≠ []) :
    ∃ a b c d, solve0 xs = some b ∧ solve1 xs = some a ∧
      solve2 xs = some d ∧ solve3 xs = some c ∧ solve4 xs = some (d - c) ∧
      Bounds (endings xs) a b ∧ Bounds (windows xs) c d := by
  obtain ⟨suffix, lo, hi, low, high, both⟩ := register_bounds xs ne
  exact ⟨_, _, lo, hi, by simp [solve0, ne], by simp [solve1, ne], high, low,
    by simp [solve4, high, low], suffix, both⟩

theorem empty_modules :
    solve0 [] = none ∧ solve1 [] = none ∧ solve2 [] = none ∧
    solve3 [] = none ∧ solve4 [] = none := by decide

-- The installed patch composes the acquired program with a pointwise
-- transformation. It maximizes total excess relative to the first reading.
theorem installed_patch (first : Int) (xs : List Int) :
    let deviations := (first :: xs).map (fun v => v - first)
    ∃ high, patch (first :: xs) = some high ∧ high ∈ windows deviations ∧
      ∀ value ∈ windows deviations, value ≤ high := by
  intro deviations
  have ne : deviations ≠ [] := by simp [deviations]
  obtain ⟨_, _, _, high, _, _, solved, _, _, _, bounds⟩ := all_modules deviations ne
  exact ⟨high, solved, bounds.upper, fun z hz => (bounds.between z hz).2⟩

example : patch [] = none := rfl
example : patch [5, 8, 7, 1, 6] = some 5 := by decide

-- Compare every earlier reading (including the current one for the
-- no-drop case) to the current reading. Retain all ordered differences.
def collect (p : List Int × List Int) (x : Int) : List Int × List Int :=
  (p.1 ++ [x], p.2 ++ (p.1 ++ [x]).map (fun v => v - x))

def differences (xs : List Int) := (xs.foldl collect ([], [])).2

theorem differences_append (xs : List Int) (x : Int) :
    differences (xs ++ [x]) =
      differences xs ++ (xs ++ [x]).map (fun v => v - x) := by
  have seen : (xs.foldl collect ([], [])).1 = xs := by
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton ys y ih => simp [List.foldl_append, collect, ih]
  simp [differences, List.foldl_append, collect, seen]

def Peak (xs : List Int) (y : Int) := y ∈ xs ∧ ∀ v ∈ xs, v ≤ y

theorem peak_append {xs ys : List Int} {a b : Int} (ha : Peak xs a) (hb : Peak ys b) :
    Peak (xs ++ ys) (levelStep a b) := by
  constructor
  · unfold levelStep
    split
    · exact List.mem_append_right _ hb.1
    · exact List.mem_append_left _ ha.1
  · intro z hz
    unfold levelStep
    rcases List.mem_append.mp hz with h | h
    · have := ha.2 z h
      split <;> omega
    · have := hb.2 z h
      split <;> omega

theorem trace_length (s : Int) (xs : List Int) :
    (trace levelStep s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [trace, ih]

theorem gauge_correct (first : Int) (xs : List Int) :
    Peak (first :: xs) ((first :: xs).foldl levelStep first) ∧
    ∃ loss, gauge (first :: xs) = some loss ∧ Peak (differences (first :: xs)) loss := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨?_, 0, ?_, ?_⟩
    · simp [Peak, levelStep]
    · simp [gauge, trace, reduce, levelStep, gap]
    · simp [Peak, differences, collect]
  | append_singleton ys x ih =>
    obtain ⟨prev, loss, run, best⟩ := ih
    let history := first :: ys
    let high := (history ++ [x]).foldl levelStep first
    have peak : Peak (history ++ [x]) high := by
      simpa only [high, history, List.foldl_append, List.foldl_cons, List.foldl_nil]
        using peak_append prev (show Peak [x] x by simp [Peak])
    have falling : Peak ((history ++ [x]).map (fun v => v - x)) (high - x) := by
      refine ⟨List.mem_map.mpr ⟨high, peak.1, rfl⟩, ?_⟩
      intro z hz
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
      have := peak.2 v hv
      omega
    refine ⟨peak, levelStep loss (high - x), ?_, ?_⟩
    · change reduce levelStep (List.zipWith gap (trace levelStep first (history ++ [x]))
          (history ++ [x])) = _
      rw [trace_append, List.zipWith_append (trace_length first history)]
      exact reduce_append levelStep _ (high - x) loss run
    · change Peak (differences (history ++ [x])) _
      rw [differences_append]
      exact peak_append best falling

example : gauge [] = none := rfl
example : gauge [1, -3, 0, 3, 0, 2] = some 4 := by decide

end Research.Generated
