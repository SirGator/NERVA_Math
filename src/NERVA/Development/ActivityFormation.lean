module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# H104 and H108 · Local evidence for new synapses

A sample is the magnitude of the previous activity of a candidate
source and the magnitude of the current activity of a receiver. The
online accumulator in the shared framework updates the receiver mean
before updating the co-moment. This model uses exact real arithmetic.
-/

@[expose] public section

namespace NERVA.Development.ActivityFormation

noncomputable section

abbrev Pair := ℝ × ℝ

structure Window where
  n : ℕ
  mx : ℝ
  my : ℝ
  co : ℝ

def empty : Window := ⟨0, 0, 0, 0⟩

def add (s : Window) (p : Pair) : Window :=
  let ny := s.my + (p.2 - s.my) / (s.n + 1 : ℝ)
  ⟨s.n + 1, s.mx + (p.1 - s.mx) / (s.n + 1 : ℝ), ny,
    s.co + (p.1 - s.mx) * (p.2 - ny)⟩

def Window.sx (s : Window) := (s.n : ℝ) * s.mx
def Window.sy (s : Window) := (s.n : ℝ) * s.my
def Window.xy (s : Window) := s.co + s.sx * s.my

theorem update (s : Window) (p : Pair) :
    (add s p).sx = s.sx + p.1 ∧
    (add s p).sy = s.sy + p.2 ∧
    (add s p).xy = s.xy + p.1 * p.2 := by
  have hn : (s.n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Window.xy, Window.sx, Window.sy, add, Nat.cast_add, Nat.cast_one]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

def collect (l : List Pair) := l.foldl add empty

/-- All raw moments agree with the corresponding finite sums. -/
theorem accumulated (l : List Pair) (s : Window) :
    (l.foldl add s).n = s.n + l.length ∧
    (l.foldl add s).sx = s.sx + (l.map Prod.fst).sum ∧
    (l.foldl add s).sy = s.sy + (l.map Prod.snd).sum ∧
    (l.foldl add s).xy = s.xy + (l.map (fun p => p.1 * p.2)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hx, hy, hxy⟩ := update s p
    obtain ⟨hn, a, b, c⟩ := ih (add s p)
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons,
      hn, a, b, c, hx, hy, hxy, add_assoc]
    simp [add, Nat.add_comm, Nat.add_left_comm]

/-- Dividing both sides by n² for n > 0 gives the population covariance. -/
theorem centered (l : List Pair) :
    (l.length : ℝ) * (collect l).co =
      l.length * (l.map (fun p => p.1 * p.2)).sum -
      (l.map Prod.fst).sum * (l.map Prod.snd).sum := by
  obtain ⟨hn,hx,hy,hxy⟩ := accumulated l empty
  change (collect l).n = _ at hn
  change (collect l).sx = _ at hx
  change (collect l).sy = _ at hy
  change (collect l).xy = _ at hxy
  simp only [empty, Window.xy, Window.sx, Window.sy, Nat.cast_zero,
    zero_mul, zero_add] at hn hx hy hxy
  rw [← hxy, ← hx, ← hy, hn]
  ring

/-- The runtime threshold on the co-moment is a test on the centered sum.
Sample count, spatial eligibility and contact budgets remain separate. -/
theorem threshold (l : List Pair) (hl : 0 < l.length) (τ : ℝ) :
    τ * l.length ≤ (collect l).co ↔
    τ * (l.length : ℝ)^2 ≤
      l.length * (l.map (fun p => p.1 * p.2)).sum -
      (l.map Prod.fst).sum * (l.map Prod.snd).sum := by
  have hn : (0 : ℝ) < l.length := by positivity
  rw [← centered,
    show τ * (l.length : ℝ)^2 = (l.length : ℝ) * (τ * l.length) by ring,
    mul_le_mul_iff_right₀ hn]

/-- A constant source contributes no centered evidence for a new contact,
irrespective of how often the receiver fires. -/
theorem constant_source (c : ℝ) (ys : List ℝ) :
    (collect (ys.map fun y => (c, y))).co = 0 := by
  have invariant : ∀ (zs : List ℝ) (s : Window), s.mx = c → s.co = 0 →
      ((zs.map fun z => (c, z)).foldl add s).co = 0 := by
    intro zs
    induction zs with
    | nil => simp
    | cons z zs ih =>
      intro s hx hc
      apply ih (add s (c, z))
      · simp [add, hx]
      · simp [add, hx, hc]
  cases ys with
  | nil => rfl
  | cons y ys =>
    apply invariant ys (add empty (c, y))
    · simp [add, empty]
    · simp [add, empty]

/-- Pooling independent sequences still combines within-sequence changes
with differences in the two means. Multiplying by the total count also
covers empty inputs. -/
theorem pooled (a b : List Pair) :
    ((a.length : ℝ) + b.length) * (collect (a ++ b)).co =
      ((a.length : ℝ) + b.length) * ((collect a).co + (collect b).co) +
      (a.length : ℝ) * b.length *
        ((collect a).mx - (collect b).mx) * ((collect a).my - (collect b).my) := by
  have moments (l : List Pair) :
      (l.map Prod.fst).sum = (l.length : ℝ) * (collect l).mx ∧
      (l.map Prod.snd).sum = (l.length : ℝ) * (collect l).my ∧
      (l.map (fun p => p.1 * p.2)).sum =
        (collect l).co + l.length * (collect l).mx * (collect l).my := by
    obtain ⟨hn, hx, hy, hxy⟩ := accumulated l empty
    simp only [empty, Window.xy, Window.sx, Window.sy, Nat.cast_zero, zero_mul,
      zero_add] at hn hx hy hxy
    rw [← hx, ← hy, ← hxy, hn]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ax, ay, axy⟩ := moments a
  obtain ⟨bx, by', bxy⟩ := moments b
  have hab := centered (a ++ b)
  simp only [List.length_append, Nat.cast_add, List.map_append, List.sum_append,
    ax, ay, axy, bx, by', bxy] at hab
  rw [hab]
  ring

/-- Consecutive states only. Each state holds source and receiver activity
at the same instant, in contrast to the lagged samples passed to add. -/
def transitions : List Pair → List Pair
  | x :: y :: rest => (|x.1|, |y.2|) :: transitions (y :: rest)
  | _ => []

theorem observed_count (states : List Pair) :
    (transitions states).length = states.length - 1 := by
  induction states with
  | nil => rfl
  | cons x tail ih =>
    cases tail with
    | nil => rfl
    | cons y ys =>
      rw [transitions, List.length_cons, ih]
      simp

/-- Two independent trajectories omit exactly the artificial boundary
transition. No endpoint contribution is added to the accumulator. -/
theorem independent_count (a b : List Pair) :
    (collect (transitions a ++ transitions b)).n = (a.length - 1) + (b.length - 1) := by
  simpa only [collect, empty, Nat.zero_add, List.length_append, observed_count] using
    (accumulated (transitions a ++ transitions b) empty).1

/-- The same four states as the framework regression test. Concatenating
them would exceed the 0.01 covariance threshold solely because of the join. -/
theorem false_contact :
    let a : List Pair := [(0, 0), (1, 0)]
    let b : List Pair := [(0, 1), (0, 0)]
    (collect (transitions a ++ transitions b)).co = 0 ∧
    (1 / 100 : ℝ) * 3 < (collect (transitions (a ++ b))).co := by
  norm_num [transitions, collect, empty, add]

end

end NERVA.Development.ActivityFormation
