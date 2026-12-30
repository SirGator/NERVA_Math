import NERVA.Learning.Homeostasis

/-!
Regular Sensory model, one processing cell at consecutive development deadlines.
A deadline may include multiple maintenance updates, including in the intervening
observation windows. Only the realised net change of structural drive enters the
accounting. The cell may acquire at most one incoming edge per deadline.
-/
namespace Research.SensoryGrowth

open Finset
noncomputable section

/-- At time zero and after each development deadline we observe the residual
drive. A candidate means that a source would be selected if search opened.
The equations refer to a successful commit. Pruning never refunds drive. -/
structure Trace where
  residual : ℕ → ℝ
  change : ℕ → ℝ
  candidate : ℕ → Prop
  added : ℕ → ℕ
  start : residual 0 = 5 / 2
  one : ∀ i, added i ≤ 1
  gate : ∀ i, added i = 1 ↔ candidate i ∧ 1 / 2 < residual i + change i
  debit : ∀ i, residual (i + 1) = residual i + change i - (added i : ℝ) / 2

def births (x : Trace) (n : ℕ) := ∑ i ∈ range n, x.added i
def net (x : Trace) (n : ℕ) := ∑ i ∈ range n, x.change i

variable (x : Trace)

theorem balance (n : ℕ) :
    x.residual n + (births x n : ℝ) / 2 = 5 / 2 + net x n := by
  induction n with
  | zero => simp [births, net, x.start]
  | succ i ih =>
    simp only [births, net, sum_range_succ, Nat.cast_add, x.debit] at *
    linarith

theorem deadline (i : ℕ) :
    x.added i = 1 ↔ x.candidate i ∧ (births x i : ℝ) + 1 < 5 + 2 * net x (i + 1) := by
  rw [x.gate]
  have h : net x (i + 1) = net x i + x.change i := sum_range_succ _ _
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith [balance x i]

/-- At a zero net change the equality case is closed, even with a candidate. -/
theorem fifth (i : ℕ) (four : births x i = 4) :
    x.added i = 1 ↔ x.candidate i ∧ 0 < net x (i + 1) := by
  rw [deadline, four]
  norm_num

/-- The measured residual immediately after the fifth debit is the
cumulative net adjustment itself, including any earlier clipping. -/
theorem fifth_residual (i : ℕ) (four : births x i = 4) (hit : x.added i = 1) :
    x.residual (i + 1) = net x (i + 1) ∧ 0 < x.residual (i + 1) := by
  have step : births x (i + 1) = births x i + x.added i := sum_range_succ _ _
  have h := balance x (i + 1)
  rw [step, four, hit] at h
  norm_num at h
  have pos := ((fifth x i four).mp hit).2
  constructor <;> linarith

/-- Exact necessary and sufficient conditions for the first four additions
and then a plateau up to the specified finite horizon. -/
theorem plateau_iff (n : ℕ) :
    (∀ i ≤ n, births x i = min i 4) ↔
      (∀ i < n, i < 4 → x.candidate i ∧ (i : ℝ) + 1 < 5 + 2 * net x (i + 1)) ∧
      (∀ i < n, 4 ≤ i → x.candidate i → net x (i + 1) ≤ 0) := by
  have step (i : ℕ) : births x (i + 1) = births x i + x.added i := sum_range_succ _ _
  constructor
  · intro h
    constructor
    · intro i hi early
      have k := h (i + 1) hi
      rw [step, h i hi.le] at k
      have a : x.added i = 1 := by omega
      have b := (deadline x i).mp a
      rwa [h i hi.le, min_eq_left early.le] at b
    · intro i hi late source
      by_contra! positive
      have f := (fifth x i (by rw [h i hi.le, min_eq_right late])).mpr ⟨source, positive⟩
      have k := h (i + 1) hi
      rw [step, h i hi.le] at k
      omega
  · rintro ⟨early, late⟩ i hi
    induction i with
    | zero => simp [births]
    | succ i ih =>
      have before := ih (by omega)
      rw [step, before]
      by_cases first : i < 4
      · have a : x.added i = 1 := by
          rw [deadline, before, min_eq_left first.le]
          exact early i hi first
        omega
      · have a : x.added i ≠ 1 := by
          rw [ne_eq, fifth x i (by omega)]
          exact fun ⟨s, p⟩ => (late i hi (by omega) s).not_gt p
        have := x.one i
        omega

/-- This upper bound allows the first few changes to be positive.
Only after the first four deadlines does the sign matter. -/
theorem four_bound (n : ℕ)
    (budget : ∀ i < n, 4 ≤ i → net x (i + 1) ≤ 0) :
    births x n ≤ min n 4 := by
  induction n with
  | zero => simp [births]
  | succ i ih =>
    have prev := ih (fun j hj => budget j (by omega))
    have step : births x (i + 1) = births x i + x.added i := sum_range_succ _ _
    have one := x.one i
    by_cases four : births x i = 4
    · have a : x.added i ≠ 1 := by
        rw [ne_eq, fifth x i four]
        exact fun h => (budget i (by omega) (by omega)).not_gt h.2
      omega
    · omega

/-- At a full round every target received one contact. -/
theorem full_round {N : ℕ} (population : Fin N → Trace) (i : ℕ) :
    (∑ j, (population j).added i) = N ↔ ∀ j, (population j).added i = 1 := by
  have h := Finset.sum_eq_sum_iff_of_le
    (s := (univ : Finset (Fin N))) (f := fun j => (population j).added i)
    (g := fun _ => 1) (fun j _ => (population j).one i)
  simpa using h

/-- A bound for the whole graph. Every other contact class stays fixed. -/
theorem stock_bound (population : Fin 256 → Trace) (n retired stock : ℕ)
    (account : stock + retired = 2783 + ∑ j, births (population j) n)
    (budget : ∀ j i, i < n → 4 ≤ i → net (population j) (i + 1) ≤ 0) :
    stock + retired ≤ 2783 + 256 * min n 4 := by
  rw [account]
  have h : (∑ j, births (population j) n) ≤ ∑ _j : Fin 256, min n 4 :=
    sum_le_sum (fun j _ => four_bound (population j) n (budget j))
  simpa using Nat.add_le_add_left h 2783

/-- The measured plateau can only attain the bound when no contacts have
been pruned and every one of the 256 targets has acquired four contacts. -/
theorem hit_iff (population : Fin 256 → Trace) (n retired stock : ℕ)
    (account : stock + retired = 2783 + ∑ j, births (population j) n)
    (budget : ∀ j i, i < n → 4 ≤ i → net (population j) (i + 1) ≤ 0) :
    stock = 3807 ↔ retired = 0 ∧ ∀ j, births (population j) n = 4 := by
  have bound (j : Fin 256) : births (population j) n ≤ 4 :=
    le_trans (four_bound (population j) n (budget j)) (min_le_right _ _)
  have total : (∑ j, births (population j) n) = 1024 ↔
      ∀ j, births (population j) n = 4 := by
    simpa using Finset.sum_eq_sum_iff_of_le
      (s := (univ : Finset (Fin 256))) (f := fun j => births (population j) n)
      (g := fun _ => 4) (fun j _ => bound j)
  have limit := stock_bound population n retired stock account budget
  rw [← total]
  omega

/-- Real-valued maintenance from the library, parametrised as in the visual model.
The following bounds refer to the ideal rule, independently of binary32 rounding. -/
def visual : NERVA.HomeostasisParams :=
  ⟨8, 50, 1/2, 1/500, -10, 20, 0, 3, 1, by norm_num, by norm_num⟩

theorem refill {d rate dt : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ rate) (ht : 0 ≤ dt) :
    NERVA.maintainStructural visual d rate dt - d ≤ dt / 10 := by
  unfold NERVA.maintainStructural NERVA.structuralRate visual
  apply sub_le_iff_le_add.mpr
  apply max_le
  · dsimp
    linarith
  · apply min_le_of_right_le
    dsimp
    nlinarith [mul_nonneg hr ht]

/-- Before any formation, a sustained rate deficit yields a lower bound
on drive after k ideal maintenance updates. The local intervals may vary.
The cap at three still applies even for a long silent period. -/
theorem deficit_floor (d rate dt : ℕ → ℝ) (k : ℕ) {gap : ℝ} (nonneg : 0 ≤ gap)
    (clock : ∀ i < k, 0 ≤ dt i)
    (deficit : ∀ i < k, gap ≤ 50 - rate i)
    (step : ∀ i < k, d (i + 1) = NERVA.maintainStructural visual (d i) (rate i) (dt i)) :
    min 3 (d 0 + gap * (∑ i ∈ range k, dt i) / 500) ≤ d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi => clock i (by omega)) (fun i hi => deficit i (by omega))
      (fun i hi => step i (by omega))
    have time := clock k (by omega)
    have inc := mul_le_mul_of_nonneg_right (deficit k (by omega)) time
    rw [step k (by omega), sum_range_succ]
    unfold NERVA.maintainStructural NERVA.structuralRate visual
    apply le_max_of_le_right
    refine le_min (min_le_left _ _) ?_
    dsimp
    rcases min_le_iff.mp prev with cap | below
    · exact (min_le_left _ _).trans (by linarith [mul_nonneg nonneg time])
    · exact (min_le_right _ _).trans (by linarith)

/-- A horizon bound even with positive replenishment. Let seconds i be
the sum of maintenance intervals charged to this target in period i.
By refill, ideal updates with nonnegative input satisfy the supply condition.
Use realised changes to check that condition separately for rounded data. -/
theorem time_bound (seconds : ℕ → ℝ) (n : ℕ)
    (clock : ∀ i < n, 0 ≤ seconds i)
    (supply : ∀ i < n, 10 * x.change i ≤ seconds i) :
    5 * (births x n : ℝ) < 25 + ∑ i ∈ range n, seconds i := by
  induction n with
  | zero => norm_num [births]
  | succ i ih =>
    have step : births x (i + 1) = births x i + x.added i := sum_range_succ _ _
    rw [step, Nat.cast_add]
    rcases (show x.added i = 0 ∨ x.added i = 1 from by have := x.one i; omega) with a | a
    · have h := ih (fun j hj => clock j (by omega)) (fun j hj => supply j (by omega))
      rw [a, Nat.cast_zero, sum_range_succ]
      linarith [clock i (by omega)]
    · have h : 10 * net x (i + 1) ≤ ∑ j ∈ range (i + 1), seconds j := by
        rw [net, Finset.mul_sum]
        exact sum_le_sum fun j hj => supply j (mem_range.mp hj)
      rw [a, Nat.cast_one]
      linarith [(deadline x i).mp a |>.2]

/-- Once drive reaches zero, even a maximally favourable refill needs
strictly more than five seconds of credited maintenance to reopen the gate.
This clock need not agree with the time between two recorded frames. -/
theorem reopen_delay {j i : ℕ} (ordered : j ≤ i) (empty : x.residual j = 0)
    (birth : x.added i = 1) {seconds : ℝ}
    (supply : 10 * (net x (i + 1) - net x j) ≤ seconds) :
    5 < seconds := by
  have monotone : births x j ≤ births x i :=
    sum_le_sum_of_subset_of_nonneg (range_mono ordered) (fun _ _ _ => Nat.zero_le _)
  have real : (births x j : ℝ) ≤ births x i := by exact_mod_cast monotone
  linarith [balance x j, (deadline x i).mp birth |>.2]

/-- No fixed four-contact cap. After four costs at the input target,
one short update just below that target reopens the search. -/
theorem reopens :
    (5 / 2 : ℝ) - 4 * (1 / 2) = 1 / 2 ∧
    NERVA.maintainStructural visual (1 / 2) 50 (1 / 10) = 1 / 2 ∧
    1 / 2 < NERVA.maintainStructural visual (1 / 2) 49 (1 / 10) := by
  norm_num [NERVA.maintainStructural, NERVA.structuralRate, visual, max_def, min_def]

end
end Research.SensoryGrowth
