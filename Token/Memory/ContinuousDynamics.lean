import Token.Execution.SequenceReplay
import Token.Stability.Contraction
import Token.Stability.HardRouting

/-!
# Event-driven token processing (H75–H81)

Time advances in discrete internal ticks. A token boundary has no intrinsic
effect. A stimulus, a pause with dynamics, or an intervention must appear
in the tick stream. The state Z can in particular be a product H × S × A × M.
It must include every variable that can affect a future step.
-/
namespace NERVA.Token.ContinuousDynamics

variable {Z X Y : Type}

inductive Event (X : Type) where
  | tick (drive : X)
  | observe

/-- Parameters are fixed throughout a run. Local adaptation is part of Z. -/
structure System (Z X Y : Type) where
  advance : Z → X → Z
  read : Z → Y

def drives (events : List (Event X)) : List X :=
  events.filterMap fun
    | .tick x => some x
    | .observe => none

namespace System

variable (m : System Z X Y)

def event (z : Z) : Event X → Z × Option Y
  | .tick x => (m.advance z x, none)
  | .observe => (z, some (m.read z))

/-- Collect outputs in chronological order. The log is external to the state. -/
def run (z : Z) (events : List (Event X)) : Z × List Y :=
  let (final, log) := SequenceReplay.record m.event z events
  (final, log.filterMap id)

theorem run_append (z : Z) (left right : List (Event X)) :
    m.run z (left ++ right) =
      let (s, first) := m.run z left
      let (t, second) := m.run s right
      (t, first ++ second) := by
  simp [run, SequenceReplay.record_append]

/-- An arbitrary cut carries the full state and keeps all earlier outputs. -/
theorem segmented (chunks : List (List (Event X))) (z : Z) (past : List Y) :
    chunks.foldl (fun acc part =>
      let (next, out) := m.run acc.1 part
      (next, acc.2 ++ out)) (z, past) =
    let (final, out) := m.run z chunks.flatten
    (final, past ++ out) := by
  induction chunks generalizing z past with
  | nil => simp [run, SequenceReplay.record]
  | cons chunk chunks ih =>
    simp only [List.foldl_cons, List.flatten_cons, ih, run_append, List.append_assoc]

/-- Inserting a read emits the pre-suffix value and preserves the continuation. -/
theorem observe_at_cut (z : Z) (left right : List (Event X)) :
    m.run z (left ++ .observe :: right) =
      let (s, first) := m.run z left
      let (t, second) := m.run s right
      (t, first ++ m.read s :: second) := by
  rw [run_append]
  simp [run, SequenceReplay.record, event]

theorem final_state (z : Z) (events : List (Event X)) :
    (m.run z events).1 = (drives events).foldl m.advance z := by
  induction events generalizing z with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [run, drives, SequenceReplay.record, event] at ih ⊢
    · exact ih _
    · exact ih _

/-- All observation schedules with the same drives have the same state
at every tick. Reads at different ticks may of course differ. -/
def atTick (z : Z) (events : List (Event X)) (k : ℕ) : Z :=
  ((drives events).take k).foldl m.advance z

theorem same_path (z : Z) (a b : List (Event X)) (h : drives a = drives b) :
    m.atTick z a = m.atTick z b := by
  funext k
  simp only [atTick, h]

/-- Once a boundary operation merges two histories, a deterministic common
suffix cannot recover distinct targets from the resulting states. -/
theorem merged_no_recall (boundary : Z → Z) (s t : Z) (suffix : List (Event X))
    (merged : boundary s = boundary t) (u v : Y) (different : u ≠ v) :
    ¬ (m.read (m.run (boundary s) suffix).1 = u ∧
       m.read (m.run (boundary t) suffix).1 = v) := by
  rw [merged]
  exact fun h => different (h.1.symm.trans h.2)

/-- Accounting for actual transitions and emitted observations. -/
theorem event_count (z : Z) (events : List (Event X)) :
    (drives events).length + (m.run z events).2.length = events.length := by
  induction events generalizing z with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [run, drives, SequenceReplay.record, event] at ih ⊢
    · rw [Nat.succ_add, ih]
    · rw [← Nat.add_assoc, ih]

/-- In a model with fixed per-tick and per-read costs, events with the same
drive history and the same number of observations have equal cost. -/
def cost (tickCost readCost : ℕ) (events : List (Event X)) : ℕ :=
  (events.map fun
    | .tick _ => tickCost
    | .observe => readCost).sum

theorem cost_eq (z : Z) (events : List (Event X)) (tickCost readCost : ℕ) :
    cost tickCost readCost events =
      (drives events).length * tickCost + (m.run z events).2.length * readCost := by
  induction events generalizing z with
  | nil => simp [cost, drives, run, SequenceReplay.record]
  | cons e rest ih =>
    cases e <;> simp [cost, run, drives, SequenceReplay.record, event, Nat.add_mul] at ih ⊢
    · rename_i x
      rw [ih (m.advance z x)]
      omega
    · rw [ih z]
      omega

section Stability

variable [MetricSpace Z] (net : System Z X ℝ) {q L : ℝ}

/-- One scalar readout, for example a particular edge's activity or the
margin between two logits. Only actual transitions contribute factors q. -/
theorem path_bound (events : List (Event X)) (s t : Z)
    (step : ∀ x, IsContraction q (fun z => net.advance z x)) (hq : 0 ≤ q)
    (read : ∀ a b, dist (net.read a) (net.read b) ≤ L * dist a b) (hL : 0 ≤ L)
    (k : ℕ) (hk : k ≤ (drives events).length) :
    |net.read (net.atTick t events k) - net.read (net.atTick s events k)| ≤
      L * (q ^ k * dist t s) := by
  rw [← Real.dist_eq]
  simpa only [atTick, List.length_take, min_eq_left hk] using
    dist_read_foldl_shared_inputs_le (step := net.advance) step hq hL read
      ((drives events).take k) t s

/-- Two histories requiring separation gap cannot both achieve that
separation after a common suffix whose bound falls strictly below it. -/
theorem separation_impossible (events : List (Event X)) (s t : Z)
    (step : ∀ x, IsContraction q (fun z => net.advance z x)) (hq : 0 ≤ q)
    (read : ∀ a b, dist (net.read a) (net.read b) ≤ L * dist a b) (hL : 0 ≤ L)
    (gap : ℝ) (small : L * (q ^ (drives events).length * dist t s) < gap) :
    |net.read (net.run t events).1 - net.read (net.run s events).1| < gap := by
  rw [net.final_state, net.final_state]
  simpa [atTick] using
    (net.path_bound events s t step hq read hL _ le_rfl).trans_lt small

/-- Observation opportunities include time zero. Observing does not cause
a new transition. An adaptive reader can take the first qualifying tick. -/
noncomputable def activeTicks (z : Z) (events : List (Event X)) (threshold : ℝ) : List ℕ :=
  (List.range ((drives events).length + 1)).filter fun k =>
    decide (threshold ≤ net.read (net.atTick z events k))

/-- Sufficient margin at every tick preserves the full activation pattern
and in particular the first eligible read time, including no such time. -/
theorem activeTicks_stable (events : List (Event X)) (s t : Z)
    (step : ∀ x, IsContraction q (fun z => net.advance z x)) (hq : 0 ≤ q)
    (read : ∀ a b, dist (net.read a) (net.read b) ≤ L * dist a b) (hL : 0 ≤ L)
    (threshold : ℝ) (margin : ∀ k ≤ (drives events).length,
      L * (q ^ k * dist t s) < |net.read (net.atTick s events k) - threshold|) :
    net.activeTicks t events threshold = net.activeTicks s events threshold := by
  apply List.filter_congr
  intro k hk
  have le := Nat.le_of_lt_succ (List.mem_range.mp hk)
  exact decide_eq_decide.mpr (HardRouting.same_branch_of_margin
    (net.path_bound events s t step hq read hL k le) (margin k le))

end Stability

end System

namespace Scalar

/-- Linear control with additive drives, no clipping or change of weights. -/
noncomputable def model (r : ℝ) : System ℝ ℝ ℝ :=
  ⟨fun s u => linearStep id r 1 u s, id⟩

theorem gain (r u : ℝ) (hr : 0 ≤ r) :
    IsContraction r (fun z => (model r).advance z u) := by
  simpa only [one_mul, abs_of_nonneg hr, model] using
    (isContraction_linearStep (φ := id) (L := 1) (by intro a b; simp) r 1 u)

/-- At unit retention the final state depends only on total input. -/
theorem unit_retention (s : ℝ) (xs : List ℝ) :
    xs.foldl (model 1).advance s = s + xs.sum := by
  induction xs generalizing s with
  | nil => simp
  | cons u us ih =>
    rw [List.foldl_cons, ih, List.sum_cons]
    simp [model, linearStep, add_assoc]

/-- Apply a constant drive for k ticks, including the silent case u = 0. -/
noncomputable def plateau (r s u : ℝ) (k : ℕ) :=
  (List.replicate k u).foldl (model r).advance s

theorem plateau_formula (r s u : ℝ) (k : ℕ) :
    plateau r s u k = r^k * s + (∑ i ∈ Finset.range k, r^i) * u := by
  unfold plateau
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, pow_succ, Finset.sum_range_succ]
    simp only [model, linearStep, id_eq]
    ring

theorem equal_budget (u : ℝ) (n : ℕ) :
    (List.replicate (n+1) (u / (n+1 : ℝ))).sum = u := by
  simp [nsmul_eq_mul]
  field_simp

/-- To match one late write in the linear control, normalize by the
sum of decay weights. This equates endpoints only. -/
theorem match_late_write (r s u : ℝ) (n : ℕ) (hr : 0 ≤ r) :
    plateau r s (u / ∑ i ∈ Finset.range (n+1), r^i) (n+1) =
      (model r).advance (plateau r s 0 n) u := by
  have hp : 0 < ∑ i ∈ Finset.range (n+1), r^i :=
    Finset.sum_pos' (fun i _ => pow_nonneg hr i) ⟨0, by simp, by simp⟩
  rw [plateau_formula, mul_div_cancel₀ _ hp.ne', plateau_formula, pow_succ]
  simp only [model, linearStep, id_eq]
  ring

theorem spread_gap (r s u : ℝ) (n k : ℕ) (hr : 0 ≤ r) :
    |plateau r s (u / (n+1 : ℝ)) k - plateau r s 0 k| =
      (∑ i ∈ Finset.range k, r^i) / (n+1 : ℝ) * |u| := by
  have hp : 0 ≤ ∑ i ∈ Finset.range k, r^i :=
    Finset.sum_nonneg fun _ _ => pow_nonneg hr _
  rw [plateau_formula, plateau_formula, mul_zero, add_zero, add_sub_cancel_left,
    abs_mul, abs_of_nonneg hp, abs_div, abs_of_pos (by positivity : 0 < (n+1 : ℝ))]
  ring

/-- Relative to a silent trajectory, uniform spreading never exceeds the
initial displacement |u| of a single pulse. -/
theorem spread_peak_le (r s u : ℝ) (n k : ℕ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hk : k ≤ n+1) :
    |plateau r s (u / (n+1 : ℝ)) k - plateau r s 0 k| ≤ |u| := by
  rw [spread_gap _ _ _ _ _ hr.1]
  refine mul_le_of_le_one_left (abs_nonneg _) ((div_le_iff₀ (by positivity)).mpr ?_)
  calc
    _ ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun i _ => pow_le_one₀ hr.1 hr.2
    _ ≤ _ := by simp; exact_mod_cast hk

theorem pulse_gap (r s u : ℝ) (n : ℕ) (hr : 0 ≤ r) :
    |plateau r ((model r).advance s u) 0 n - plateau r s 0 (n+1)| = r^n * |u| := by
  simp only [plateau_formula, mul_zero, add_zero, pow_succ, model, linearStep, id_eq, one_mul]
  rw [show r^n * (r * s + u) - r^n * r * s = r^n * u by ring,
    abs_mul, abs_of_nonneg (pow_nonneg hr n)]

/-- At the final tick, spreading can leave *more* displacement than
the early pulse with the same budget. -/
theorem spread_end_ge (r s u : ℝ) (n : ℕ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |plateau r ((model r).advance s u) 0 n - plateau r s 0 (n+1)| ≤
      |plateau r s (u / (n+1 : ℝ)) (n+1) - plateau r s 0 (n+1)| := by
  rw [pulse_gap _ _ _ _ hr.1, spread_gap _ _ _ _ _ hr.1]
  refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr ?_) (abs_nonneg _)
  calc
    _ = ∑ _i ∈ Finset.range (n+1), r^n := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun _ hi =>
      pow_le_pow_of_le_one hr.1 hr.2 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- Both inequalities can be strict. With half retention and unit total
drive, two half pulses give 1/2 then 3/4 versus 1 then 1/2. -/
theorem two_ticks (s : ℝ) :
    |plateau (1/2) s (1/2) 1 - plateau (1/2) s 0 1| = 1/2 ∧
    |plateau (1/2) s (1/2) 2 - plateau (1/2) s 0 2| = 3/4 ∧
    |plateau (1/2) ((model (1/2)).advance s 1) 0 1 - plateau (1/2) s 0 2| = 1/2 := by
  rw [pulse_gap _ _ _ _ (by norm_num)]
  norm_num [plateau_formula, Finset.sum_range_succ]

end Scalar

end NERVA.Token.ContinuousDynamics
