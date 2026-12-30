import Token.Stability.ContextPair

/-!
# When the summed assignment margin hides an incorrect choice

All margins include division by the response contrast temperature. The two
direct output neurons exchange roles on the second trajectory. The auxiliary
loss does not compare the other ports. The ordinary language objective does.
-/
namespace NERVA.Token.ResponseMargins

noncomputable section

open Real

def penalty (t : ℝ) := log (1 + exp (-t))
def strength (t : ℝ) := exp (-t) / (1 + exp (-t))

/-- Existing swapped-assignment loss per differing target pair. -/
def joint (x y : ℝ) := penalty (x + y)

/-- Same value and derivatives on equal gaps. Each side pays for a mistake. -/
def separate (x y : ℝ) := (penalty (2*x) + penalty (2*y)) / 2

theorem direct {V : Type} (x y : V → ℝ) (a b : V) :
    joint (x a - x b) (y b - y a) = penalty (ContextPair.contrast x y a b) := by
  unfold joint ContextPair.contrast
  congr 1
  ring

theorem transfer (x y bias : ℝ) :
    joint (x + bias) (y - bias) = joint x y := by
  unfold joint
  congr 1
  ring

theorem equal (t : ℝ) : separate t t = joint t t := by
  unfold separate joint
  rw [two_mul]
  ring

private theorem factor (x y : ℝ) :
    (1 + exp (-(2*x))) * (1 + exp (-(2*y))) =
      (1 + exp (-(x+y))) ^ 2 + (exp (-x) - exp (-y)) ^ 2 := by
  rw [neg_add, exp_add, two_mul, two_mul, neg_add, neg_add, exp_add, exp_add]
  ring

private theorem log_form (x y : ℝ) :
    2 * separate x y = log ((1 + exp (-(2*x))) * (1 + exp (-(2*y)))) ∧
    2 * joint x y = log ((1 + exp (-(x+y)))^2) := by
  unfold separate joint penalty
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  constructor <;> ring

/-- At fixed contrast the increase vanishes exactly for equal gaps. -/
theorem penalty_strict (x y : ℝ) : joint x y < separate x y ↔ x ≠ y := by
  obtain ⟨hl,hr⟩ := log_form x y
  by_cases h : x = y
  · subst y
    simp [equal]
  have ne : exp (-x) - exp (-y) ≠ 0 := by
    simpa [sub_ne_zero, Real.exp_eq_exp] using h
  have hpos := sq_pos_of_ne_zero ne
  have hlt : 2 * joint x y < 2 * separate x y := by
    rw [hr,hl,factor]
    exact Real.log_lt_log (by positivity) (lt_add_of_pos_right _ hpos)
  exact iff_of_true (by linarith) h

/-- In a quartet with the same per-row alternative, exchanging partners
from (0,1),(2,3) to (0,2),(1,3) cannot change the separate objective.
This is equality as functions of all trainable parameters. -/
theorem separate_partners {Θ : Type} (x y z w : Θ → ℝ) :
    (fun θ => separate (x θ) (y θ) + separate (z θ) (w θ)) =
    (fun θ => separate (x θ) (z θ) + separate (y θ) (w θ)) := by
  funext θ
  unfold separate
  ring

private theorem exp_joint (x y : ℝ) :
    exp (joint x y) = 1 + exp (-x) * exp (-y) := by
  unfold joint penalty
  rw [Real.exp_log (by positivity), neg_add, exp_add]

/-- Joint penalties depend on the pairing. Their exponentiated
difference factors into two comparisons within equal-target rows. -/
theorem partner_factor (x y z w : ℝ) :
    exp (joint x y + joint z w) - exp (joint x z + joint y w) =
    (exp (-x) - exp (-w)) * (exp (-y) - exp (-z)) := by
  rw [exp_add, exp_add, exp_joint, exp_joint, exp_joint, exp_joint]
  ring

theorem same_joint_partners (x y z w : ℝ) :
    joint x y + joint z w = joint x z + joint y w ↔ x = w ∨ y = z := by
  rw [← Real.exp_eq_exp, ← sub_eq_zero, partner_factor, mul_eq_zero]
  simp [sub_eq_zero, Real.exp_eq_exp]

theorem derivative (t : ℝ) : HasDerivAt penalty (-strength t) t := by
  have d := (((hasDerivAt_id' t).neg.exp).const_add (1 : ℝ)).log (by positivity)
  change HasDerivAt (fun v => log (1 + exp (-v))) _ _
  simpa [strength, neg_div] using d

theorem derivative_joint (x y : ℝ) :
    HasDerivAt (fun t => joint t y) (-strength (x+y)) x := by
  simpa [joint, Function.comp_def] using
    (derivative (x+y)).comp x ((hasDerivAt_id' x).add_const y)

theorem derivative_separate (x y : ℝ) :
    HasDerivAt (fun t => separate t y) (-strength (2*x)) x := by
  have d := (derivative (2*x)).comp x ((hasDerivAt_id' x).const_mul 2)
  have f := (d.add_const (penalty (2*y))).div_const 2
  have h : (-strength (2*x) * (2 * 1)) / 2 = -strength (2*x) := by ring
  rw [h] at f
  exact f

theorem derivative_joint_right (x y : ℝ) :
    HasDerivAt (fun t => joint x t) (-strength (x+y)) y := by
  have swap : (fun t => joint x t) = (fun t => joint t x) := by
    funext t
    unfold joint
    rw [add_comm]
  rw [swap, add_comm x y]
  exact derivative_joint y x

theorem derivative_separate_right (x y : ℝ) :
    HasDerivAt (fun t => separate x t) (-strength (2*y)) y := by
  have swap : (fun t => separate x t) = (fun t => separate t x) := by
    funext t
    unfold separate
    rw [add_comm]
  rw [swap]
  exact derivative_separate y x

theorem decreasing : StrictAnti strength := by
  intro x y h
  unfold strength
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [exp_lt_exp.mpr (neg_lt_neg h)]

/-- A weaker answer gets a larger derivative magnitude, and vice versa. -/
theorem relative (x y : ℝ) (h : x < y) :
    strength (2*y) < strength (x+y) ∧ strength (x+y) < strength (2*x) :=
  ⟨decreasing (by linarith), decreasing (by linarith)⟩

/-- A wrong or tied answer cannot lose its auxiliary supervision as its
partner becomes easier. This concerns the logit gap before backpropagation. -/
theorem wrong {y : ℝ} (miss : y ≤ 0) : 1 / 2 ≤ strength (2*y) := by
  have e : (1:ℝ) ≤ exp (-(2*y)) := one_le_exp_iff.mpr (by linarith)
  unfold strength
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

theorem masked {x y : ℝ} (confident : log 99 ≤ x + y) :
    strength (x+y) ≤ 1 / 100 := by
  have large : 99 ≤ exp (x+y) := (Real.log_le_iff_le_exp (by norm_num)).mp confident
  have small : exp (-(x+y)) ≤ 1 / 99 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) large
  unfold strength
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end
end NERVA.Token.ResponseMargins
