import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! E8e. Cumulative correct demonstrations after the common misleading
history. A demonstration counts the example displayed by the lab regardless
of which action the network selects. The blind probes run on separate
copies. See NERVA_Modell/research/echo/{E8e.md,dose.py,spacing.py}.
-/
namespace Research.EchoDose

inductive Cue | x | xx deriving DecidableEq

def other : Cue → Cue | .x => .xx | .xx => .x

def lesson (first : Cue) : ℕ → List Cue
  | 0 => []
  | n + 1 => first :: lesson (other first) n

/-- At odd intermediate probes the starting cue has one extra demonstration. -/
theorem counts (first : Cue) (n : ℕ) :
    (lesson first n).length = n ∧
    (lesson first n).count first = (n + 1) / 2 ∧
    (lesson first n).count (other first) = n / 2 := by
  induction n generalizing first with
  | zero => simp [lesson]
  | succ n ih =>
    obtain ⟨len, odd, even⟩ := ih (other first)
    have twice : other (other first) = first := by cases first <;> rfl
    have ne : first ≠ other first := by cases first <;> decide
    rw [twice] at even
    rw [lesson, List.length_cons, len, List.count_cons_self, even,
      List.count_cons_of_ne ne, odd]
    omega

def doses := [12, 24, 36]
def tally (first : Cue) (n : ℕ) :=
  (n, (lesson first n).count .x, (lesson first n).count .xx)

theorem registered (first : Cue) :
    doses.map (tally first) = [(12, 6, 6), (24, 12, 12), (36, 18, 18)] := by
  cases first <;> decide

/-- Twelve more demonstrations restart with the same cue after each even
checkpoint. This identity concerns the presentation sequence only. -/
theorem continuation (first : Cue) {n : ℕ} (even : n % 2 = 0) :
    lesson first (n + 12) = lesson first n ++ lesson first 12 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => omega
    | k + 2 =>
      have h := ih k (by omega) (by omega)
      change first :: other first :: lesson (other (other first)) (k + 12) =
        first :: other first :: (lesson (other (other first)) k ++ lesson first 12)
      have twice : other (other first) = first := by cases first <;> rfl
      rw [twice, h]

/-- The state must include all history needed for a deterministic step.
This is the condition expected of a faithful restore with no feedback
from blind tests or from the separate 32-window retention branch. -/
theorem resume {State : Type} (step : State → Cue → State) (initial : State)
    (first : Cue) {n : ℕ} (checkpoint : n = 12 ∨ n = 24) :
    (lesson first (n + 12)).foldl step initial =
      (lesson first 12).foldl step ((lesson first n).foldl step initial) := by
  rw [continuation first (by omega), List.foldl_append]

/-- At a fixed lag the two booleans identify guest and starting cue.
Only the four x and xx tests count here. Synthetic results illustrate why
separate first successes cannot be pooled into one successful dose. -/
def staggered (dose : ℕ) (guest start : Bool) (_ : Fin 4) :=
  decide (dose = if guest = start then 12 else 24)

theorem common_dose_required :
    (∀ g s, ∃ n ∈ doses, ∀ i, staggered n g s i = true) ∧
    ¬ (∃ n ∈ doses, ∀ g s i, staggered n g s i = true) := by decide

/-! Single-decision readout with two motors, indexed externally by the
desired and rival actions for the current cue. In examples/echo/lesson.rs
the two volleys are at 600 − lag and 600 µs. With 10 µs conduction and
readout at 610 µs, a cue decays for lag µs. The late input is the effective
sum remaining after any refractory exclusions. Blind input uses lag 300
and no late volley. The strict motor threshold is 0.25.

The time constant in examples/echo.rs is 300 µs. We assume fixed effective
sums for the comparison, zero carry and equilibrium, no reset and no other
inputs. These are exact real calculations. The synthetic sums below are
neither measured weights nor an asserted learning trajectory.
-/
noncomputable def gain (lag : ℕ) := Real.exp (-(lag : ℝ) / 300)
noncomputable def drive (lag : ℕ) (early late : ℝ) := gain lag * early + late

/-- With ε = 0 this is the strict two-port decision. A positive ε budgets
separate absolute errors on the two recorded potentials. -/
def wins (ε chosen rival : ℝ) : Prop :=
  1 / 4 + ε < chosen ∧ rival + 2 * ε < chosen

theorem measured {ε p q x y : ℝ} (safe : wins ε p q)
    (lower : p - ε ≤ x) (upper : y ≤ q + ε) : 1 / 4 < x ∧ y < x := by
  unfold wins at safe
  constructor <;> linarith

theorem attenuation : 1 / 3 < gain 300 ∧ gain 450 < 1 / 4 := by
  constructor
  · have h := one_div_lt_one_div_of_lt (Real.exp_pos _) Real.exp_one_lt_three
    unfold gain
    rw [neg_div, Real.exp_neg]
    norm_num [one_div] at h ⊢
    exact h
  · have h : 4 < Real.exp 1 * Real.exp (1 / 2) := by
      have m := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / 2))
        (Real.exp_pos 1).le
      linarith [Real.exp_one_gt_d9]
    rw [← Real.exp_add] at h
    unfold gain
    rw [neg_div, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    norm_num at h ⊢
    linarith

/-- One unit of early drive favours the rival. Only the desired motor
receives the late example. At 450 µs the guided action is correct, at
300 µs the guided action is wrong, and the blind action is wrong. -/
def dissociation (ε aid : ℝ) :=
  wins ε (drive 450 0 aid) (drive 450 1 0) ∧
  wins ε (drive 300 1 0) (drive 300 0 aid) ∧
  wins ε (drive 300 1 0) (drive 300 0 0)

theorem example_interval (aid : ℝ) :
    dissociation 0 aid ↔ 1 / 4 < aid ∧ aid < gain 300 := by
  obtain ⟨lo, hi⟩ := attenuation
  simp only [dissociation, wins, drive, mul_zero, zero_add, add_zero, mul_one]
  constructor
  · rintro ⟨⟨a, _⟩, ⟨_, b⟩, _⟩
    exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    exact ⟨⟨a, hi.trans a⟩, ⟨by linarith, b⟩, ⟨by linarith, by linarith⟩⟩

/-- An explicit example robust even to 1/128 error per port. Actual f32
rounding bounds would need independent verification before applying it. -/
theorem example_with_margin : dissociation (1 / 128) (5 / 16) := by
  obtain ⟨lo, hi⟩ := attenuation
  simp only [dissociation, wins, drive, mul_zero, zero_add, add_zero, mul_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals linarith

end Research.EchoDose
