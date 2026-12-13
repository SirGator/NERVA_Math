import Research.Model.FastMemory

/-! The search interface receives a fixed integer upper bound for each
source. A full reading only subtracts a natural penalty. This proof
concerns identities and scores, independently of how the brain, encoder
or question produced the penalty. A finite reading budget is separate. -/
namespace Research.DocumentMemory

structure Candidate where
  address : ℕ
  upper : ℤ
  penalty : ℕ
  deriving DecidableEq

def score (x : Candidate) : ℤ := x.upper - x.penalty

def prefer (a b : Candidate) : Candidate :=
  if score a < score b then b else a

def sorted (xs : List Candidate) : Prop :=
  xs.Pairwise (fun a b => b.upper ≤ a.upper)

def scan (a : Candidate) (xs : List Candidate) : Candidate :=
  xs.foldl prefer a

def selective (a : Candidate) : List Candidate → Candidate
  | [] => a
  | b :: rest => if b.upper ≤ score a then a else selective (prefer a b) rest

theorem upper_bound (x : Candidate) : score x ≤ x.upper := by
  unfold score
  omega

theorem stable_tie (a b : Candidate) (h : score b ≤ score a) :
    prefer a b = a := by
  exact ite_eq_right (not_lt.mpr h)

theorem scan_monotone (a : Candidate) (xs : List Candidate) :
    score a ≤ score (scan a xs) := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons b rest ih =>
    change score a ≤ score (scan (prefer a b) rest)
    refine le_trans ?_ (ih (prefer a b))
    unfold prefer
    split <;> omega

theorem scan_unchanged (a : Candidate) (xs : List Candidate)
    (h : ∀ b ∈ xs, b.upper ≤ score a) : scan a xs = a := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    change scan (prefer a b) rest = a
    rw [stable_tie a b (le_trans (upper_bound b) (h b (by simp)))]
    exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem certified (a b : Candidate) (rest : List Candidate)
    (order : sorted (b :: rest)) (cut : b.upper ≤ score a) :
    scan a (b :: rest) = a := by
  apply scan_unchanged
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact cut
  · exact le_trans ((List.pairwise_cons.mp order).1 c hc) cut

/-- Equality of the winning record, even on ties and for negative scores. -/
theorem selective_exact (a : Candidate) (xs : List Candidate) (order : sorted xs) :
    selective a xs = scan a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih =>
    rw [selective]
    split
    · exact (certified a b rest order (by assumption)).symm
    · exact ih (prefer a b) (List.pairwise_cons.mp order).2

/-- The bound is sharp if nothing is known about the next penalty
except nonnegativity. The next source with zero penalty witnesses it. -/
theorem sharp (a b : Candidate) (rest : List Candidate) (h : score a < b.upper) :
    score a < score (scan a ({ b with penalty := 0 } :: rest)) := by
  let c := { b with penalty := 0 }
  have win : score a < score c := by simpa [score, c] using h
  change score a < score (scan (prefer a c) rest)
  rw [show prefer a c = c from ite_eq_left win]
  exact lt_of_lt_of_le win (scan_monotone c rest)

/-- An arbitrary visited prefix may be replaced by its winning record. -/
theorem after_prefix (a : Candidate) (xs ys : List Candidate) (order : sorted ys) :
    selective (scan a xs) ys = scan a (xs ++ ys) := by
  rw [selective_exact _ _ order]
  exact (List.foldl_append).symm

theorem scan_le (a : Candidate) (xs : List Candidate) (u : ℤ)
    (ha : score a ≤ u) (hs : ∀ b ∈ xs, b.upper ≤ u) : score (scan a xs) ≤ u := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b rest ih =>
    change score (scan (prefer a b) rest) ≤ u
    apply ih
    · unfold prefer
      split
      · exact le_trans (upper_bound b) (hs b (by simp))
      · exact ha
    · exact fun c hc => hs c (List.mem_cons_of_mem _ hc)

/-- Quantitative residual uncertainty when the reading budget runs out.
This only bounds the model score, never the loss of answer F1. -/
theorem residual (a b : Candidate) (rest : List Candidate) (order : sorted (b :: rest)) :
    0 ≤ score (scan a (b :: rest)) - score a ∧
    score (scan a (b :: rest)) - score a ≤ max 0 (b.upper - score a) := by
  have lo := scan_monotone a (b :: rest)
  have hi : score (scan a (b :: rest)) ≤ max (score a) b.upper := by
    apply scan_le _ _ _ (le_max_left _ _)
    intro x hx
    apply le_trans _ (le_max_right _ _)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (List.pairwise_cons.mp order).1 _ hx
  omega

/-- Every length of budget admits a strictly better candidate one place later. -/
theorem cap_can_fail (k : ℕ) :
    ∃ (a b : Candidate) (xs : List Candidate), xs.length = k ∧ sorted (xs ++ [b]) ∧
      score (scan a xs) < score (scan a (xs ++ [b])) := by
  let a : Candidate := ⟨0, 1, 2⟩
  let b : Candidate := ⟨k+1, 0, 0⟩
  let xs := (List.range k).map (fun i => Candidate.mk (i+1) 1 2)
  have every : ∀ x ∈ xs, x.upper = 1 ∧ score x = -1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    norm_num [score]
  have same (ys : List Candidate) (h : ∀ x ∈ ys, score x = -1) : scan a ys = a := by
    induction ys with
    | nil => rfl
    | cons x rest ih =>
      change scan (prefer a x) rest = a
      rw [stable_tie a x (by rw [h x (by simp)]; norm_num [a, score])]
      exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
  refine ⟨a, b, xs, by simp [xs], ?_, ?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨?_, by simp, ?_⟩
    · unfold xs
      rw [List.pairwise_map]
      exact List.pairwise_of_forall fun _ _ => le_rfl
    · intro x hx y hy
      obtain rfl := List.mem_singleton.mp hy
      rw [(every x hx).1]
      norm_num [b]
  · have first := same xs fun x hx => (every x hx).2
    rw [← after_prefix a xs [b] (by simp [sorted]), first]
    simp [selective, prefer, score, a, b]

/-! A tighter check can rule out a single candidate even when its
original upper bound is high. The fixed-point model below assumes
a common positive denominator, an explicit upper error bound, and
three ordered thresholds for each yet unknown scalar input. -/

structure Group where
  first : ℤ
  second : ℤ
  third : ℤ
  active : ℕ

def contribution (g : Group) : ℤ :=
  match g.active with
  | 0 => 0
  | 1 => g.first
  | 2 => g.first + g.second
  | _ => g.first + g.second + g.third

def peak (g : Group) : ℤ :=
  max (max 0 g.first) (max (g.first + g.second) (g.first + g.second + g.third))

theorem group_bound (g : Group) : contribution g ≤ peak g := by
  unfold contribution peak
  split <;> omega

theorem sum_bound (groups : List Group) :
    (groups.map contribution).sum ≤ (groups.map peak).sum := by
  induction groups with
  | nil => exact le_rfl
  | cons g rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (group_bound g) ih

theorem drive_bound (base value slack : ℤ) (groups : List Group)
    (error : value - (base + (groups.map contribution).sum) ≤ slack) :
    value ≤ base + (groups.map peak).sum + slack := by
  have h := sum_bound groups
  omega

def deduction (unit scale value : ℤ) : ℤ :=
  scale * (unit - max (-unit) (min unit value)) / (2 * unit)

theorem deduction_antitone (unit scale x y : ℤ) (hu : 0 < unit) (hs : 0 ≤ scale)
    (h : x ≤ y) : deduction unit scale y ≤ deduction unit scale x := by
  unfold deduction
  apply Int.ediv_le_ediv
  · omega
  · apply Int.mul_le_mul_of_nonneg_left _ hs
    omega

/-- No assumption about sorting is needed for dropping one record.
Only the check at that record must pass. -/
theorem omit_one (a b : Candidate) (rest : List Candidate) (groups : List Group)
    (unit scale base value slack : ℤ) (hu : 0 < unit) (hs : 0 ≤ scale)
    (error : value - (base + (groups.map contribution).sum) ≤ slack)
    (actual : (b.penalty : ℤ) = deduction unit scale value)
    (check : b.upper - deduction unit scale (base + (groups.map peak).sum + slack) ≤ score a) :
    scan a (b :: rest) = scan a rest := by
  have low := deduction_antitone unit scale _ _ hu hs (drive_bound _ _ _ _ error)
  have tie : score b ≤ score a := by
    unfold score at *
    omega
  change scan (prefer a b) rest = scan a rest
  rw [stable_tie a b tie]

end Research.DocumentMemory
