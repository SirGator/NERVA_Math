module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import NERVA.Dynamics.Interaction

/-!
# Presynaptic transfer and a two-stimulus contrast

The two controls below are the fixed bias and gain from soft routing. The
calculation concerns a single response with fixed effective weights. It
provides no lower bound for a trained graph with other inputs or unequal
paths. In particular the other nonlinearities are still present at zero gain.
-/
@[expose] public section

namespace NERVA.Dynamics.SourceTransfer

open Real
noncomputable section

/-- Presynaptic signal before multiplying by effective synaptic weight. -/
def signal (b g x : ℝ) : ℝ := x * sigmoid (b + g * x)

/-- Source derivative used in the CPU and CUDA backward passes. -/
theorem derivative (b g x : ℝ) :
    HasDerivAt (signal b g)
      (sigmoid (b + g * x) * (1 + g * x * (1 - sigmoid (b + g * x)))) x := by
  have ha := ((hasDerivAt_id' x).const_mul g).const_add b
  have hs := (hasDerivAt_sigmoid (b + g * x)).comp x ha
  convert (hasDerivAt_id' x).mul hs using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

/-- At rest changing only the gain preserves the linear response. -/
theorem derivative_zero (b g : ℝ) :
    HasDerivAt (signal b g) (sigmoid b) 0 := by
  simpa using derivative b g 0

/-- Currents from a pair of opposite source activities with equal weights.
Also the second difference for two equal perturbations around zero. -/
def pair (b g x : ℝ) : ℝ := signal b g x + signal b g (-x)

theorem pair_formula (b g x : ℝ) :
    pair b g x = x * (sigmoid (b + g * x) - sigmoid (b - g * x)) := by
  unfold pair signal
  rw [mul_neg, ← sub_eq_add_neg]
  ring

@[simp] theorem pair_neg (b g x : ℝ) : pair b g (-x) = pair b g x := by
  simp [pair, add_comm]

@[simp] theorem pair_zero (b g : ℝ) : pair b g 0 = 0 := by
  simp [pair_formula]

@[simp] theorem linear_cancel (b x : ℝ) : pair b 0 x = 0 := by
  simp [pair_formula]

theorem pair_strictMono (b : ℝ) {x : ℝ} (hx : 0 < x) :
    StrictMono (fun g => pair b g x) := by
  intro g h gh
  have hs := mul_lt_mul_of_pos_right gh hx
  change pair b g x < pair b h x
  rw [pair_formula, pair_formula]
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub (sigmoid_lt (by linarith)) (sigmoid_lt (by linarith))) hx

theorem pair_pos (b : ℝ) {g x : ℝ} (hg : 0 < g) (hx : 0 < x) :
    0 < pair b g x := by
  simpa using pair_strictMono b hx hg

/-- Even at high gain the response is bounded by the positive input. -/
theorem pair_lt (b g : ℝ) {x : ℝ} (hx : 0 < x) : pair b g x < x := by
  rw [pair_formula]
  apply mul_lt_of_lt_one_right hx
  exact (sub_lt_self _ (sigmoid_pos _)).trans (sigmoid_lt_one _)

/-- Weak inputs contribute quadratically at fixed nonnegative gain. -/
theorem pair_quadratic (b : ℝ) {g x : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x) :
    pair b g x ≤ g * x ^ 2 / 2 := by
  rcases hg.eq_or_lt with h | h
  · simp [← h]
  rcases hx.eq_or_lt with hx0 | hx'
  · simp [← hx0]
  have lt : b - g*x < b + g*x := by linarith [mul_pos h hx']
  obtain ⟨c, _, eq⟩ := exists_hasDerivAt_eq_slope sigmoid
    (fun z => sigmoid z * (1 - sigmoid z)) lt continuous_sigmoid.continuousOn
    (fun z _ => hasDerivAt_sigmoid z)
  have bound : (sigmoid (b + g*x) - sigmoid (b - g*x)) / (b + g*x - (b - g*x)) ≤ 1 / 4 := by
    rw [← eq]
    nlinarith [sq_nonneg (sigmoid c - 1 / 2)]
  rw [pair_formula]
  calc
    _ ≤ x * (1 / 4 * (b + g*x - (b - g*x))) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr lt)).mp bound) hx
    _ = _ := by ring

/-- Two antagonistic inputs u and v can drive two opposed pairs of
sources by their sum and difference. The map below compares the two
currents before any additional cell dynamics. -/
def currents (b g u v : ℝ) (same : Bool) : ℝ :=
  if same then pair b g (u + v) else pair b g (u - v)

/-- Margin at each corner after applying an arbitrary shared strictly
increasing output response. The equal effective weights and the lack of
other differential currents are explicit in the definition of currents. -/
theorem classified (b : ℝ) {g a : ℝ} (hg : 0 < g) (ha : 0 < a)
    {f : ℝ → ℝ} (hf : StrictMono f) (bit₁ bit₂ : Bool) :
    let u := if bit₁ then a else -a
    let v := if bit₂ then a else -a
    let same := bit₁ == bit₂
    f (currents b g u v (!same)) < f (currents b g u v same) := by
  have pos := pair_pos b hg (add_pos ha ha)
  have opp : pair b g (-a + -a) = pair b g (a+a) := by
    rw [show -a + -a = -(a+a) by ring, pair_neg]
  cases bit₁ <;> cases bit₂ <;>
    simp [currents, sub_eq_add_neg, opp] <;> exact hf pos

/-- Exact alternating output margin for equal-amplitude binary inputs. -/
theorem four_corners (b g a : ℝ) :
    Interaction.mixed (currents b g a a) (currents b g a (-a))
      (currents b g (-a) a) (currents b g (-a) (-a)) true false =
        4 * pair b g (a+a) := by
  have opp : pair b g (-a + -a) = pair b g (a+a) := by
    rw [show -a + -a = -(a+a) by ring, pair_neg]
  simp [Interaction.mixed, currents, sub_eq_add_neg, opp]
  ring

end
end NERVA.Dynamics.SourceTransfer
