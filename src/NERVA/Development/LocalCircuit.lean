module

public import NERVA.Development.ActivityFormation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Local evidence for excitation and inhibition

Take a source receiving two nonnegative drives through a rectifier.
An independent receiver is paired with an event exactly on the two
single stimuli. This models the first growth window before there are
incoming contacts. It is not a statement about arbitrary recurrent
representations. Local correction compares two receiver observations.
-/
@[expose] public section

namespace NERVA.Development.LocalCircuit

open ActivityFormation
noncomputable section

def response (t x : ℝ) : ℝ := max 0 (x - t)

def exposures (t a b : ℝ) : List Pair :=
  [(response t 0, 0), (response t a, 1), (response t b, 1), (response t (a+b), 0)]

/-- The measured covariance equals minus one eighth of the mixed difference.
The co-moment is four times that population covariance. -/
theorem first_window (t a b : ℝ) :
    (collect (exposures t a b)).co / 4 =
      (response t a + response t b - response t 0 - response t (a+b)) / 8 := by
  have h := centered (exposures t a b)
  norm_num [exposures] at h
  unfold exposures
  linarith

theorem convex_current {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    response t a + response t b ≤ response t 0 + response t (a+b) := by
  have h0 : response t 0 = 0 := max_eq_left (by linarith)
  rw [h0, zero_add]
  unfold response
  rcases le_total a t with h | h <;> rcases le_total b t with k | k
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr k), zero_add]
    exact le_max_left _ _
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr k), zero_add]
    exact le_max_of_le_right (by linarith)
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr k), add_zero]
    exact le_max_of_le_right (by linarith)
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr k)]
    exact le_max_of_le_right (by linarith)

/-- A positive threshold cannot accept any source of this class.
Rescaling or ranking eligible contacts cannot repair an empty set. -/
theorem positive_covariance_blocked {t a b τ : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 < τ) :
    ¬ τ * 4 ≤ (collect (exposures t a b)).co := by
  have hc := first_window t a b
  have hm := convex_current ht ha hb
  linarith

/-- Even perfect local separation is impossible without a downward
path if both drives can only increase the receiver's current. -/
theorem excitatory_only {single both threshold : ℝ} (h : single ≤ both) :
    ¬ (threshold < single ∧ both ≤ threshold) :=
  fun p => (not_lt.mpr (h.trans p.2)) p.1

/-- A nonnegative cue and a free response are available at the same
postsynaptic cell at different times. The source polarity is ±1. -/
def correction (sign x cue free : ℝ) : ℝ := sign * x * (cue - free)

theorem recruit_excitation {x cue free : ℝ} (hx : 0 < x) (h : free < cue) :
    0 < correction 1 x cue free ∧ correction (-1) x cue free < 0 := by
  have hp := mul_pos hx (sub_pos.mpr h)
  unfold correction
  constructor <;> linarith

theorem recruit_inhibition {x cue free : ℝ} (hx : 0 < x) (h : cue < free) :
    correction 1 x cue free < 0 ∧ 0 < correction (-1) x cue free := by
  have hp := mul_pos hx (sub_pos.mpr h)
  unfold correction
  constructor <;> linarith

/-- With one unchanged source and an unclipped update, the current
moves towards the paired response for either polarity. This identity
does not assume that the following nonlinear output is equal to the current. -/
theorem single_contact (sign x cue free η : ℝ) (hs : sign^2 = 1) :
    free + sign * x * (η * correction sign x cue free) - cue =
      (1 - η * x^2) * (free - cue) := by
  unfold correction
  linear_combination η * x^2 * (cue - free) * hs

end
end NERVA.Development.LocalCircuit
