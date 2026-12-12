import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! E8g. External accounting for NERVA_Modell/research/echo/counter.py.
Each branch continues one E8e state with 24 examples at spacing 450 µs.
A position-only rule below sees the column immediately after the cue.
The real guided decision also sees a demonstration. Padding shifts its
location, so this comparison alone does not isolate a causal feature.
-/
namespace Research.EchoCounter

inductive Start | x | y deriving DecidableEq
inductive Arm | control | counter deriving DecidableEq
inductive Cue | plain | left | right | both deriving DecidableEq
inductive Reply | a | d | silent deriving DecidableEq

def text : Cue → String
  | .plain => "x" | .left => "x " | .right => " x" | .both => "xx"

def column : Cue → ℕ | .plain => 1 | _ => 2
theorem columns (c : Cue) : column c = (text c).length := by cases c <;> decide
def target : Cue → Reply | .both => .d | _ => .a
def strip : Cue → Cue | .both => .both | _ => .plain

def singleTurn (s : Start) (j : ℕ) :=
  j % 2 == (if s = .x then 0 else 1)

def atIndex (s : Start) (arm : Arm) (j : ℕ) : Cue :=
  if singleTurn s j then
    match arm with
    | .control => .plain
    | .counter => if j / 2 % 2 = 0 then .left else .right
  else .both

def lesson (s : Start) (arm : Arm) := (List.range 24).map (atIndex s arm)

/-- Same example sequence after removing padding, including the first
twelve control trials repeated from the previous continuation. -/
theorem matched (s : Start) :
    let a := lesson s .control
    let b := lesson s .counter
    a.length = 24 ∧ b.length = 24 ∧ b.map strip = a ∧ b.map target = a.map target ∧
      (b.map target).count .a = 12 ∧ (b.map target).count .d = 12 ∧
      a.take 12 = (List.replicate 6 (if s = .x then [.plain, .both] else [.both, .plain])).flatten ∧
      b.filter (· != .both) = (List.replicate 6 [.left, .right]).flatten ∧
      b.map column = List.replicate 24 2 := by
  cases s <;> decide

theorem control_counts (s : Start) :
    (lesson s .control).Perm (List.replicate 12 .plain ++ List.replicate 12 .both) := by
  apply List.perm_iff_count.mpr
  intro c
  cases s <;> cases c <;> decide

theorem counter_counts (s : Start) :
    (lesson s .counter).Perm
      (List.replicate 6 .left ++ List.replicate 6 .right ++ List.replicate 12 .both) := by
  apply List.perm_iff_count.mpr
  intro c
  cases s <;> cases c <;> decide

/-- All 24 examples count. Silence is a miss for either requested key. -/
def errors (s : Start) (arm : Arm) (rule : Cue → Reply) :=
  (lesson s arm).countP fun c => rule c != target c

def position (p : ℕ → Reply) (c : Cue) := p (column c)

theorem control_errors (s : Start) (p : ℕ → Reply) :
    errors s .control (position p) =
      (if p 1 = .a then 0 else 12) + (if p 2 = .d then 0 else 12) := by
  unfold errors
  rw [(control_counts s).countP_eq]
  simp only [List.countP_append, List.countP_replicate]
  simp [position, column, target]

theorem counter_errors (s : Start) (p : ℕ → Reply) :
    errors s .counter (position p) = if p 2 = .silent then 24 else 12 := by
  unfold errors
  rw [(counter_counts s).countP_eq]
  simp only [List.countP_append, List.countP_replicate]
  cases h : p 2 <;> simp [position, column, target, h]

theorem sharp (s : Start) :
    let old := position fun n => if n = 1 then .a else .d
    errors s .control old = 0 ∧ errors s .counter old = 12 ∧
      ∀ p, 12 ≤ errors s .counter (position p) := by
  intro old
  unfold old
  rw [control_errors, counter_errors]
  refine ⟨by decide, by decide, ?_⟩
  intro p
  rw [counter_errors]
  split <;> decide

/-- For a fixed cue-to-answer table, perfect separation entails a
difference at the same column, irrespective of how the plain cue fares. -/
theorem perfect (s : Start) (r : Cue → Reply) :
    errors s .counter r = 0 ↔
      r .left = .a ∧ r .right = .a ∧ r .both = .d ∧
        ¬ ∃ p, ∀ c ∈ lesson s .counter, r c = position p c := by
  have split : errors s .counter r = 0 ↔
      r .left = .a ∧ r .right = .a ∧ r .both = .d := by
    unfold errors
    rw [(counter_counts s).countP_eq]
    simp only [List.countP_append, List.countP_replicate]
    simp [target, and_assoc]
  constructor
  · intro h
    obtain ⟨hl, hr, hb⟩ := split.mp h
    refine ⟨hl, hr, hb, ?_⟩
    rintro ⟨p, hp⟩
    have eq : errors s .counter r = errors s .counter (position p) := by
      apply List.countP_congr
      intro c hc
      rw [hp c hc]
    have bound := (sharp s).2.2 p
    omega
  · exact fun h => split.mpr ⟨h.1, h.2.1, h.2.2.1⟩

/-- A randomized estimator using only that column has the same response
probabilities on every example. Summing marginal error probabilities
requires no independence. This is an expectation, not a pathwise bound. -/
theorem expected_errors (s : Start) (pa pd quiet : ℝ)
    (nonneg : 0 ≤ pa ∧ 0 ≤ pd ∧ 0 ≤ quiet) (total : pa + pd + quiet = 1) :
    let miss := fun c => 1 - if target c = .a then pa else pd
    let expected := ((lesson s .counter).map miss).sum
    expected = 12 + 12 * quiet ∧ 12 ≤ expected := by
  intro miss expected
  unfold expected
  rw [((counter_counts s).map miss).sum_eq]
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate]
  simp [miss, target]
  constructor <;> linarith

/-- Practice accuracy alone cannot establish cue use. A predictor with
the start and trial index can follow the alternation without any images. -/
theorem schedule_only (s : Start) (arm : Arm) :
    (lesson s arm).map target =
      (List.range 24).map (fun j => if singleTurn s j then .a else .d) := by
  cases s <;> cases arm <;> decide

/-- In the fixed-column blind triple each case occurs once. Changing
from d to a at column two improves that score despite losing every
double. Both rules make twelve mistakes under the training frequencies. -/
theorem masked_loss (s : Start) :
    let before := position fun n => if n = 1 then .a else .d
    let after := position fun _ => .a
    let hits := fun r : Cue → Reply =>
      [Cue.left, .right, .both].countP fun c => r c == target c
    errors s .counter before = 12 ∧ errors s .counter after = 12 ∧
      hits before = 1 ∧ hits after = 2 ∧
      before .both = target .both ∧ after .both ≠ target .both := by
  intro before after hits
  unfold before after hits
  rw [counter_errors, counter_errors]
  decide

end Research.EchoCounter
