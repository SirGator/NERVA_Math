import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Research.Model.Grounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional controls for a two-panel experiment. None of the scores
below feed the learner. All examples are synthetic. -/
namespace Research.IntrinsicMotivation

inductive Press where
  | a | d | rest
  deriving DecidableEq

abbrev Path := ℕ → Fin 4
def moving (p : Path) := ∀ n, p n ≠ p (n + 1)

-- One equally bright disjoint block per panel. Every accepted move
-- changes two blocks' worth of pixels, regardless of spatial direction.
-- h includes all preceding slots, with at most one press in each.
def changed (p : Path) (key : Press) (h : List Press) : ℕ :=
  let n := h.dropLast.count key
  if h.getLast? = some key ∧ p n ≠ p (n + 1) then 2 else 0

def compressed (left right : Path) (h : List Press) :=
  (changed left .a h, changed right .d h)

/-- Equality holds *conditional on the same action prefix*. Different
actions need not produce equal changes. Constancy of brightness is implicit.
A controller may adapt, count time, remember its own actions, or use a
random tape in its state. This null covers any fixed-window side score. -/
theorem blind_swap {S : Type} (step : S → ℕ × ℕ → S × Press) (initial : S)
    {c r : Path} (hc : moving c) (hr : moving r) (n : ℕ)
    (score : List Press → ℤ) :
    score (Grounding.dialogue step initial (compressed c r) n).2 -
    score (Grounding.dialogue step initial (compressed r c) n).2 = 0 := by
  have swap : compressed c r = compressed r c := by
    funext h
    unfold moving at hc hr
    simp [compressed, changed, hc, hr]
  rw [swap, sub_self]

/-- A fixed spatial cue can break this null with no learning. After one
probe on each side from position 0, compare which panel moved to 1.
The actual motor policy need not implement this synthetic discriminator. -/
def cue (left right : Fin 4) : ℤ :=
  (if left = 1 then 1 else 0) - (if right = 1 then 1 else 0)

example : ([1, 2, 3] : List (Fin 4)).map (fun r => cue 1 r - cue r 1) = [0, 2, 2] := by
  decide

/-! A local adaptive trace. For retention q in [0,1] each update moves
toward zero on exposure to this feature and toward one in its absence. -/
def adapt (q target x : ℚ) : ℕ → ℚ
  | 0 => x
  | n+1 => target + q * (adapt q target x n - target)

theorem trace_formula (q target x : ℚ) (n : ℕ) :
    adapt q target x n = target + q ^ n * (x - target) := by
  induction n with
  | zero => simp [adapt]
  | succ n ih => rw [adapt, ih, pow_succ]; ring

theorem habituation {q x : ℚ} (hq : 0 < q) (forget : q < 1) (hx : 0 < x) (n : ℕ) :
    0 < adapt q 0 x (n+1) ∧ adapt q 0 x (n+1) < adapt q 0 x n := by
  simp only [trace_formula, sub_zero, zero_add]
  rw [pow_succ, mul_right_comm]
  exact ⟨mul_pos (mul_pos (pow_pos hq n) hx) hq,
    mul_lt_of_lt_one_right (mul_pos (pow_pos hq n) hx) forget⟩

/-- After one exposure and g intervening absences, even a perfectly
predictable return elicits at least the following response. -/
theorem return_floor {q x : ℚ} (hq : 0 ≤ q) (hx : 0 ≤ x) (g : ℕ) :
    1 - q ^ g ≤ adapt q 1 (adapt q 0 x 1) g := by
  rw [trace_formula, trace_formula]
  simp only [pow_one, sub_zero, zero_add]
  linarith only [mul_nonneg (pow_nonneg hq g) (mul_nonneg hq hx)]

example : adapt (1/2) 1 (adapt (1/2) 0 0 1) 3 = 7/8 := by decide +kernel

/-! Compare two frozen predictors against the *same* next outcome, at
the same history. Uniform conditional support implies equal weighting.
The following sums are numerators, before division by the support size. -/
section Progress
variable {α : Type} [DecidableEq α]

def miss (guess outcome : α) : ℤ := if guess = outcome then 0 else 1

theorem noise_loss {s : Finset α} {guess : α} (hg : guess ∈ s) :
    (∑ y ∈ s, miss guess y) = (s.card : ℤ) - 1 := by
  have h (y : α) : miss guess y = 1 - (if guess = y then 1 else 0) := by
    unfold miss
    split <;> decide
  simp [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, hg]

theorem noise_gain {s : Finset α} {old fresh : α} (ho : old ∈ s) (hf : fresh ∈ s)
    (change : old ≠ fresh) :
    (∑ y ∈ s, (miss old y - miss fresh y)) = 0 ∧
    (∑ y ∈ s, max (miss old y - miss fresh y) 0) = 1 := by
  constructor
  · rw [Finset.sum_sub_distrib, noise_loss ho, noise_loss hf, sub_self]
  · have h (y : α) :
        max (miss old y - miss fresh y) 0 = if fresh = y then 1 else 0 := by
      by_cases eq : fresh = y
      · subst y
        simp [miss, change]
      · simp only [miss, ite_eq_right eq]
        split <;> decide
    simp [h, Finset.sum_ite_eq, hf]

end Progress

/-! Optional diagnostic for two-sided selection. Index successive active
choices, or keep rests and count only adjacent opposite keys. This is a
conditional margin test, not a claim about a particular motor decoder. -/

def aboveMargin (h x : ℚ) : Press → Prop
  | .a => h ≤ x
  | .d => x ≤ -h
  | .rest => True

def reversal (first next : Press) : ℚ :=
  if (first = .a ∧ next = .d) ∨ (first = .d ∧ next = .a) then 1 else 0

/-- Each reversal costs at least 2(h-e) of total variation of the
underlying signed drive. Only informative for margin h > error e. -/
theorem switch_budget (output : ℕ → Press) (drive measured : ℕ → ℚ) (h e : ℚ)
    (gate : ∀ i, aboveMargin h (measured i) (output i))
    (bound : ∀ i, |measured i - drive i| ≤ e) (n : ℕ) :
    2 * (h - e) * (∑ i ∈ Finset.range n, reversal (output i) (output (i+1))) ≤
      ∑ i ∈ Finset.range n, |drive (i+1) - drive i| := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have g := gate i
  have g' := gate (i+1)
  have ⟨lo, hi⟩ := abs_le.mp (bound i)
  have ⟨lo', hi'⟩ := abs_le.mp (bound (i+1))
  unfold reversal
  split
  · rename_i change
    rcases change with ⟨a, b⟩ | ⟨a, b⟩
    · simp only [a, b, aboveMargin] at g g'
      linarith only [g, g', hi, lo', neg_le_abs (drive (i+1) - drive i)]
    · simp only [a, b, aboveMargin] at g g'
      linarith only [g, g', hi', lo, le_abs_self (drive (i+1) - drive i)]
  · rw [mul_zero]
    exact abs_nonneg _

-- Sharp failure at h=e=1 with stationary underlying drive zero.
-- Conversely, a constant A choice passes a strict margin forever.
example : aboveMargin 1 1 .a ∧ aboveMargin 1 (-1) .d ∧
    |(1 : ℚ) - 0| ≤ 1 ∧ |(-1 : ℚ) - 0| ≤ 1 ∧ reversal .a .d = 1 := by
  simp [aboveMargin, reversal]
  decide +kernel

example : ∀ _i : ℕ, aboveMargin 1 2 .a := by
  intro _
  exact show (1 : ℚ) ≤ 2 by decide +kernel

end Research.IntrinsicMotivation
