import Std

/-!
Two ordinary A/D channels, minimum one spike, count then first-spike
tie breaking. Counts and first timestamps are for one complete valid
observation window. A timestamp for an empty channel is ignored.
The external tap clock starts at index zero in each new session.

Activity in the null model means one decoded tap at an eligible release,
not the presence of motor spikes. Closed windows never contribute a tap.
No stochastic assumption about the actual recurrent learner is inferred.
-/
namespace Research.MotorRest

inductive Key where
  | a | d
  deriving DecidableEq

structure Window where
  a : Nat
  d : Nat
  firstA : Nat
  firstD : Nat

def proposed (w : Window) : Option Key :=
  if w.a > w.d then some .a
  else if w.d > w.a then some .d
  else if w.a = 0 then none
  else if w.firstA < w.firstD then some .a
  else if w.firstD < w.firstA then some .d
  else none

theorem rest_iff (w : Window) :
    proposed w = none ↔
      (w.a = 0 ∧ w.d = 0) ∨ (0 < w.a ∧ w.a = w.d ∧ w.firstA = w.firstD) := by
  unfold proposed
  grind

theorem a_iff (w : Window) :
    proposed w = some .a ↔
      w.d < w.a ∨ (0 < w.a ∧ w.a = w.d ∧ w.firstA < w.firstD) := by
  unfold proposed
  grind

theorem d_iff (w : Window) :
    proposed w = some .d ↔
      w.a < w.d ∨ (0 < w.d ∧ w.a = w.d ∧ w.firstD < w.firstA) := by
  unfold proposed
  grind

def sent (period index : Nat) (w : Window) : Option Key :=
  if (index + 1) % period = 0 then proposed w else none

/-- At a positive configured period, distinguish suppressed nonempty
proposals from the two intrinsic reasons for no key. -/
theorem no_tap (period index : Nat) (w : Window) :
    sent period index w = none ↔
      (w.a = 0 ∧ w.d = 0) ∨ (0 < w.a ∧ w.a = w.d ∧ w.firstA = w.firstD) ∨
      ((index + 1) % period ≠ 0 ∧ proposed w ≠ none) := by
  have rest := rest_iff w
  unfold sent
  split <;> grind

-- Three eligible windows per 24 observations. The first seven proposals
-- are not queued. Only the eighth window's own result can pass there.
example : (List.range 24).filter (fun i => (i + 1) % 8 == 0) = [7, 15, 23] := by decide
example : proposed ⟨2, 2, 3, 5⟩ = some .a ∧ proposed ⟨2, 2, 5, 3⟩ = some .d ∧
    proposed ⟨2, 2, 3, 3⟩ = none ∧ proposed ⟨2, 1, 5, 3⟩ = some .a ∧
    sent 8 6 ⟨2, 1, 5, 3⟩ = none ∧ sent 8 7 ⟨2, 1, 5, 3⟩ = some .a := by decide

/-! Exact counting with natural multiplicities. At each independent release,
a uniform draw has k active and r idle outcomes, with k+r positive.
Thus p=k/(k+r), including both endpoints. For one specified key k counts
only this key. Other keys are excluded from successful sequences, but
remain in the denominator of the fair-letter experiment. -/

/-- Either the first release supplies the single key, or it is idle and
the unique key occurs later. All alternatives with two taps are excluded. -/
def single (k r : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => k * r ^ n + r * single k r n

theorem single_count (k r n : Nat) :
    single k r (n+1) = (n+1) * k * r ^ n := by
  induction n with
  | zero => simp [single]
  | succ n ih =>
    rw [single, ih, Nat.pow_succ]
    grind

theorem every_window (k r : Nat) : single k r 24 = 24 * k * r ^ 23 :=
  single_count k r 23

/-- The nonnegative slack is exactly (2k-r)²(k+4r). No division, rounding,
or search over a grid of activity probabilities is used. -/
theorem slack (k r : Nat) :
    4 * ((k : Int) + r)^3 - 9 * (single k r 3 : Int) =
      (2 * (k : Int) - r)^2 * (k + 4 * (r : Int)) := by
  rw [single_count k r 2]
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow]
  grind

/-- 3p(1-p)^2 ≤ 4/9, with equality at p = 1/3. -/
theorem single_bound (k r : Nat) : 9 * single k r 3 ≤ 4 * (k + r)^3 := by
  have nonneg := Int.mul_nonneg (Int.sq_nonneg (2 * (k : Int) - r))
    (show (0 : Int) ≤ k + 4 * (r : Int) by omega)
  rw [← slack] at nonneg
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow]
  omega

theorem sharp (k r : Nat) :
    9 * single k r 3 = 4 * (k + r)^3 ↔ 2 * k = r := by
  have factor := slack k r
  constructor
  · intro equality
    have e := congrArg (fun x : Nat => (x : Int)) equality
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow] at e
    have zero : (2 * (k : Int) - r)^2 * (k + 4 * (r : Int)) = 0 := by omega
    rw [show ∀ x : Int, x^2 = x * x by intro x; grind, Int.mul_eq_zero,
      Int.mul_eq_zero] at zero
    omega
  · intro h
    rw [← h, single_count k (2*k) 2]
    grind

/-- Each slot now has a equiprobable A outcomes, a equiprobable D outcomes,
and r idle ones. A single specified letter and two idles has chance ≤ 2/9.
The same bound need not hold for an arbitrary biased choice of key. -/
theorem fair_letter_bound (a r : Nat) :
    9 * single a r 3 ≤ 2 * (2*a + r)^3 := by
  have twice : single (2*a) r 3 = 2 * single a r 3 := by
    rw [single_count (2*a) r 2, single_count a r 2]
    grind
  have both := single_bound (2*a) r
  rw [twice] at both
  omega

example : 9 * single 1 4 3 = 2 * (2*1 + 4)^3 := by decide

section Probability
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- Polynomial form also covers arbitrary real-valued probabilities in
the unit interval, without importing Mathlib or assuming rational p. -/
theorem activity_probability (p : R) (lo : 0 ≤ p) (hi : p ≤ 1) :
    0 ≤ 3*p*(1-p)^2 ∧ 9*(3*p*(1-p)^2) ≤ 4 := by
  have pos := OrderedRing.mul_nonneg lo (OrderedRing.sq_nonneg (a := 1-p))
  have fac : 4 - 9*(3*p*(1-p)^2) = (3*p-1)^2*(4-3*p) := by grind
  have gap := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := 3*p-1))
    (show 0 ≤ 4-3*p by grind)
  constructor <;> grind

/-- If the unconditional chance of the specified tap is h with 2h = p,
the chance of that one tap and two silences is at most 2/9. -/
theorem letter_probability (p h : R) (lo : 0 ≤ p) (hi : p ≤ 1) (fair : 2*h = p) :
    9*(3*h*(1-p)^2) ≤ 2 := by
  have upper := (activity_probability p lo hi).2
  have twice : 2*(3*h*(1-p)^2) = 3*p*(1-p)^2 := by rw [← fair]; grind
  grind

end Probability

-- Uniformly selecting one of three active positions couples the outcomes.
-- Every slot has activity rate 1/3, yet every trial contains one tap.
example : let rows := [[true,false,false], [false,true,false], [false,false,true]]
    (∀ row ∈ rows, row.count true = 1) ∧
    ∀ i ∈ List.range 3, (rows.map (fun row => row[i]?)).count (some true) = 1 := by decide

/-- Opposed one-letter goals cannot both pass on the same sent sequence.
There may be zero hits, including silence, repeats and extra letters. -/
theorem same_sequence (xs : List Key) : ¬(xs = [.a] ∧ xs = [.d]) := by
  rintro ⟨rfl, h⟩
  cases h

end Research.MotorRest
