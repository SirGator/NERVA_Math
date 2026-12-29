module

public import NERVA.Dynamics.CellSelectivity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

/-!
# The state-dependent update of a continuous NERVA cell

This is the deterministic, single-state tanh case. The aggregated synaptic
and external current `z` precedes the cell bias. The update fraction is
independent of the decision to release a short-term synaptic trace.
All local derivatives concern real arithmetic and a fixed upstream branch.
-/

@[expose] public section

namespace NERVA.Dynamics.CellUpdate
open Real
noncomputable section

def fraction (r a c z x : ℝ) := sigmoid (r*x + a*z + c)

def candidate (m b z x : ℝ) := tanh (m*x + z + b)

def step (r a c m b z x : ℝ) :=
  let u := fraction r a c z x
  (1-u)*x + u*candidate m b z x

/-- State remains bounded at any input and any finite real parameters. -/
theorem bounded (r a c m b z : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    |step r a c m b z x| ≤ 1 := by
  let u := fraction r a c z x
  have hu : 0 ≤ u := sigmoid_nonneg _
  have hv : 0 ≤ 1-u := sub_nonneg.mpr (sigmoid_le_one _)
  unfold step
  refine le_trans (abs_add_le ..) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg hu]
  have h := mul_le_mul_of_nonneg_left (abs_tanh_lt_one (m*x+z+b)).le hu
  change (1-u)*|x| + u*|tanh (m*x+z+b)| ≤ 1
  linarith [mul_le_mul_of_nonneg_left hx hv]

theorem tanh_gradient (x : ℝ) : HasDerivAt tanh (1-tanh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  simp only [tanh_eq_sinh_div_cosh]
  convert h using 1
  · funext y
    exact tanh_eq_sinh_div_cosh y
  · have hn := (cosh_pos x).ne'
    field_simp

/-- A single proof of the seven local contributions in the pullback.
The independently differentiable paths allow any simultaneous parameter,
input and state perturbation. `d` is the incoming scalar adjoint. -/
theorem pullback {r a c m b z x : ℝ → ℝ} {dr da dc dm db dz dx t : ℝ}
    (hr : HasDerivAt r dr t) (ha : HasDerivAt a da t) (hc : HasDerivAt c dc t)
    (hm : HasDerivAt m dm t) (hb : HasDerivAt b db t)
    (hz : HasDerivAt z dz t) (hx : HasDerivAt x dx t) (d : ℝ) :
    let u := fraction (r t) (a t) (c t) (z t) (x t)
    let v := candidate (m t) (b t) (z t) (x t)
    let q := d*u*(1-v^2)
    let s := d*(v-x t)*u*(1-u)
    HasDerivAt (fun w => d * step (r w) (a w) (c w) (m w) (b w) (z w) (x w))
      ((d*(1-u) + q*m t + s*r t)*dx + (q + s*a t)*dz +
       (q*x t)*dm + q*db + (s*x t)*dr + (s*z t)*da + s*dc) t := by
  have hu := (hasDerivAt_sigmoid _).comp t (((hr.mul hx).add (ha.mul hz)).add hc)
  have hv := (tanh_gradient _).comp t (((hm.mul hx).add hz).add hb)
  have h := ((((hasDerivAt_const t (1:ℝ)).sub hu).mul hx).add (hu.mul hv)).const_mul d
  dsimp only [step, fraction, candidate]
  convert h using 1
  · rfl
  · simp only [Pi.sub_apply, Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    ring

/-- Local sensitivity to the previous activity with the current held fixed. -/
theorem state_deriv (r a c m b z x : ℝ) :
    let u := fraction r a c z x
    let v := candidate m b z x
    HasDerivAt (step r a c m b z)
      ((1-u) + u*(1-v^2)*m + (v-x)*u*(1-u)*r) x := by
  have h := pullback (hasDerivAt_const x r) (hasDerivAt_const x a)
    (hasDerivAt_const x c) (hasDerivAt_const x m) (hasDerivAt_const x b)
    (hasDerivAt_const x z) (hasDerivAt_id' x) 1
  simpa only [one_mul, mul_one, mul_zero, add_zero] using h

/-- Bounded differences between candidate and old activity give a sufficient
condition for preservation of scalar order, including a nonconstant gate. -/
theorem slope_lower {r m x : ℝ} (a c b z : ℝ)
    (hr : |r| ≤ 1/2) (hm : 0 ≤ m) (hx : |x| ≤ 1) :
    (1-fraction r a c z x)^2 ≤ deriv (step r a c m b z) x := by
  rw [(state_deriv r a c m b z x).deriv]
  let u := fraction r a c z x
  let v := candidate m b z x
  have hu : 0 ≤ u := sigmoid_nonneg _
  have hv : 0 ≤ 1-u := sub_nonneg.mpr (sigmoid_le_one _)
  have hc : 0 ≤ 1-v^2 := sub_nonneg.mpr (tanh_sq_lt_one _).le
  have hd : |v - x| ≤ 2 := by
    refine le_trans (abs_sub _ _) ?_
    have ht : |v| < 1 := abs_tanh_lt_one _
    linarith
  have he : |(v-x)*r| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hd hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hw := mul_le_mul_of_nonneg_right (abs_le.mp he).1 (mul_nonneg hu hv)
  change (1-u)^2 ≤ 1-u + u*(1-v^2)*m + (v-x)*u*(1-u)*r
  linarith [mul_nonneg (mul_nonneg hu hc) hm]

theorem ordered {r m : ℝ} (a c b z : ℝ) (hr : |r| ≤ 1/2) (hm : 0 ≤ m) :
    MonotoneOn (step r a c m b z) (Set.Icc (-1:ℝ) 1) := by
  have D (x : ℝ) := (state_deriv r a c m b z x).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (D x).continuousAt.continuousWithinAt)
    (fun x _ => (D x).differentiableWithinAt)
  intro x hx
  exact le_trans (sq_nonneg _) (slope_lower a c b z hr hm (abs_le.mpr (interior_subset hx)))

/-- If both histories arrive through the old scalar state, no common
threshold separates the two diagonal pairs of histories and stimuli. -/
theorem no_diagonal {r m x y : ℝ} (a c b z w : ℝ) (hr : |r| ≤ 1/2) (hm : 0 ≤ m)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ¬ CellSelectivity.separates (step r a c m b z x) (step r a c m b z y)
      (step r a c m b w x) (step r a c m b w y) := by
  apply CellSelectivity.common_order
  have p := ordered a c b z hr hm
  have q := ordered a c b w hr hm
  rcases le_total x y with h | h
  · exact Or.inl ⟨p (abs_le.mp hx) (abs_le.mp hy) h, q (abs_le.mp hx) (abs_le.mp hy) h⟩
  · exact Or.inr ⟨p (abs_le.mp hy) (abs_le.mp hx) h, q (abs_le.mp hy) (abs_le.mp hx) h⟩

/-- With zero candidate memory, dividing the threshold comparison by
a positive factor separates the dependence on state and on stimulus. -/
theorem threshold_additive (r a c b z x t : ℝ) :
    (1+exp (-(r*x+a*z+c))) * exp (a*z+c) * (step r a c 0 b z x - t) =
      exp (-(r*x)) * (x-t) + exp (a*z+c) * (tanh (z+b)-t) := by
  have he : exp (-(r*x+a*z+c)) * exp (a*z+c) = exp (-(r*x)) := by
    rw [← exp_add]
    ring_nf
  unfold step fraction candidate
  simp only [zero_mul, zero_add, sigmoid_def]
  rw [← he]
  have hp := exp_pos (-(r*x+a*z+c))
  field_simp
  ring

private theorem zero_order (r a c b z w x y : ℝ) :
    ¬ max (step r a c 0 b z x) (step r a c 0 b w y) <
      min (step r a c 0 b z y) (step r a c 0 b w x) := by
  intro separated
  obtain ⟨t, low, high⟩ := exists_between separated
  let score := fun i j : ℝ => exp (-(r*j)) * (j-t) + exp (a*i+c) * (tanh (i+b)-t)
  have neg (i j : ℝ) (h : step r a c 0 b i j < t) : score i j < 0 := by
    dsimp only [score]
    rw [← threshold_additive]
    exact mul_neg_of_pos_of_neg (mul_pos (add_pos one_pos (exp_pos _)) (exp_pos _)) (sub_neg.mpr h)
  have pos (i j : ℝ) (h : t < step r a c 0 b i j) : 0 < score i j := by
    dsimp only [score]
    rw [← threshold_additive]
    exact mul_pos (mul_pos (add_pos one_pos (exp_pos _)) (exp_pos _)) (sub_pos.mpr h)
  have h := add_lt_add (neg z x (max_lt_iff.mp low).1) (neg w y (max_lt_iff.mp low).2)
  have g := add_lt_add (pos z y (lt_min_iff.mp high).1) (pos w x (lt_min_iff.mp high).2)
  dsimp only [score] at h g
  linarith

/-- Gate dependence on the state, however strong, cannot implement
a diagonal decision alone when the candidate ignores the old state. -/
theorem no_diagonal_zero (r a c b z w x y : ℝ) :
    ¬ CellSelectivity.separates (step r a c 0 b z x) (step r a c 0 b z y)
      (step r a c 0 b w x) (step r a c 0 b w y) := by
  intro h
  rcases h with h | h
  · exact zero_order r a c b z w x y h
  · exact zero_order r a c b z w y x h

/-- A witness using the same two channels with a nonzero memory
coefficient. The input and state enter the gate and the candidate. -/
theorem diagonal_witness :
    CellSelectivity.separates
      (step 8 8 6 1 0 (-5/4) (1/4)) (step 8 8 6 1 0 (-5/4) (3/4))
      (step 8 8 6 1 0 (-3/4) (1/4)) (step 8 8 6 1 0 (-3/4) (3/4)) := by
  have he : 2 < exp 1 := by linarith [add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)]
  have he2 : 4 < exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith
  have hlow : sigmoid (-2) < 1 / 5 := by
    rw [sigmoid_def, neg_neg]
    have hp : 0 < 1 + exp 2 := by linarith
    field_simp
    linarith
  have hhigh : 4/5 < sigmoid 2 := by
    rw [sigmoid_neg] at hlow
    linarith
  have hv : tanh (-1/2) < -1/3 := by
    rw [tanh_eq, div_lt_div_iff₀ (add_pos (exp_pos _) (exp_pos _)) (by norm_num)]
    have h := mul_lt_mul_of_pos_left he (exp_pos (-1/2))
    rw [← exp_add, show (-1:ℝ)/2 + 1 = -(-1/2) by norm_num] at h
    linarith
  have h1 : 0 < step 8 8 6 1 0 (-5/4) (1/4) := by
    norm_num [step, fraction, candidate]
    linarith [mul_lt_mul_of_pos_left (tanh_lt_one 1) (sigmoid_pos (-2))]
  have ht : 1/3 < tanh (1/2) := by
    rw [neg_div, tanh_neg] at hv
    linarith
  have h2 : step 8 8 6 1 0 (-5/4) (3/4) < 0 := by
    norm_num [step, fraction, candidate]
    linarith [mul_lt_mul_of_pos_left ht (sigmoid_pos 2)]
  have h3 : step 8 8 6 1 0 (-3/4) (1/4) < 0 := by
    norm_num [step, fraction, candidate]
    linarith [mul_lt_mul_of_pos_left ht (sigmoid_pos 2)]
  have h4 : 0 < step 8 8 6 1 0 (-3/4) (3/4) := by
    norm_num [step, fraction, candidate]
    linarith [sigmoid_lt_one 6]
  exact Or.inr ((max_lt h2 h3).trans (lt_min h1 h4))

end
end NERVA.Dynamics.CellUpdate
