import NERVA.Dynamics.TraceStability
import Token.Memory.SynapticTrace

/-!
# Sensitivity of the signed trace at local release times

The time series contains one signed product per release. The product
uses the previous released activity of the source and the present activity
of the receiver. The comparison fixes this series, independently of how
it was produced.
-/

namespace NERVA.Token.WriteStability
open NERVA.Dynamics.TraceStability
noncomputable section

def update (α b g m k e s : ℝ) : ℝ :=
  synapticTraceWrite 1 s (9 / 40 * α * e * synapticWriteGate b g m (-k) e s)

/-- Connect the coefficient form directly with the existing signed update. -/
theorem signed_update (α b g m k pre post p s : ℝ) :
    update α b g m k (p * pre * post) s =
      synapticTraceStep 1 s (α * synapticWriteGate b g m (-k) (p * pre * post) s)
        pre post p := by
  unfold update synapticTraceStep
  congr 1
  ring

private theorem as_step (α b g k e s : ℝ) :
    update α b g 0 k e s =
      max (-(9/10)) (min (9/10) (step (1/1000) (9/40*α) k (b + g*|e|) e s)) := by
  simp only [update, synapticTraceWrite, synapticWriteGate, step, z, one_mul, zero_mul,
    add_zero, neg_mul, sub_eq_add_neg]

/-- At one release, the upper bound applies for either sign of the edge. -/
theorem signed_bound {α k e : ℝ} (hα : 0 ≤ α) (hk : 0 ≤ k) (he : |e| ≤ 1)
    (budget : 9/40*α*k ≤ 8/1000) (b g x y : ℝ) :
    |update α b g 0 k e x - update α b g 0 k e y| ≤ |x-y| := by
  rw [as_step, as_step]
  apply (clip_bound ..).trans
  exact nonexpansive (by norm_num) (by positivity) hk he (by linarith) _ _ _

/-- Finite histories may contain arbitrary reversals. Inactive ticks are
omitted because neither decay nor a write occurs between releases. -/
theorem common_history {α k : ℝ} (hα : 0 ≤ α) (hk : 0 ≤ k)
    (budget : 9/40*α*k ≤ 8/1000) (b g : ℝ) (events : List ℝ)
    (bounded : ∀ e ∈ events, |e| ≤ 1) (x y : ℝ) :
    |events.foldl (fun s e => update α b g 0 k e s) x -
      events.foldl (fun s e => update α b g 0 k e s) y| ≤ |x-y| := by
  induction events generalizing x y with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons]
    apply (ih (fun u hu => bounded u (List.mem_cons_of_mem _ hu)) _ _).trans
    exact signed_bound hα hk (bounded _ (by simp)) budget _ _ _ _

/-- The selected 12-4 setting uses scale 0.002 and agreement -16. -/
theorem selected (events : List ℝ) (bounded : ∀ e ∈ events, |e| ≤ 1) (x y : ℝ) :
    |events.foldl (fun s e => update (1/500) (-1/2) 12 0 16 e s) x -
      events.foldl (fun s e => update (1/500) (-1/2) 12 0 16 e s) y| ≤ |x-y| := by
  apply common_history _ _ _ _ _ _ bounded <;> norm_num

def chosen (s e : ℝ) := update (1/500) (-1/2) 12 0 16 e s

/-- On an idle tick, padding a history by zero evidence exactly preserves
a bounded trace. This also allows the two clocks to differ. -/
theorem idle {x : ℝ} (hx : x ∈ Set.Icc (-(9/10) : ℝ) (9/10)) : chosen x 0 = x := by
  simp [chosen, update, synapticTraceWrite, min_eq_right hx.2, max_eq_right hx.1]

theorem selected_error {e : ℝ} (he : |e| ≤ 1) (f x y : ℝ) :
    |chosen x e - chosen y f| ≤ |x-y| + 9/2500 * |e-f| := by
  have drift : |chosen y e - chosen y f| ≤ 9/2500 * |e-f| := by
    unfold chosen
    rw [as_step, as_step]
    apply (clip_bound ..).trans
    apply (evidence_bound (by norm_num) (by norm_num) (by norm_num) he _ _ _ _).trans
    norm_num
  apply (abs_sub_le (chosen x e) (chosen y e) (chosen y f)).trans
  exact add_le_add (signed_bound (by norm_num) (by norm_num) he (by norm_num) _ _ _ _) drift

/-- Bound on accumulated sensitivity with distinct causal activity
histories. This does not assume that the full recurrent graph contracts. -/
theorem trajectory_error (events : List (ℝ × ℝ))
    (h : ∀ p ∈ events, |p.1| ≤ 1) (x y : ℝ) :
    |events.foldl (fun s p => chosen s p.1) x -
      events.foldl (fun s p => chosen s p.2) y| ≤
      |x-y| + 9/2500 * (events.map (fun p => |p.1-p.2|)).sum := by
  induction events generalizing x y with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    apply (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) _ _).trans
    linarith [selected_error (h p (by simp)) p.2 x y]

def damped (e s : ℝ) := update (13/100) (-1/2) 12 (-12) 8 e s

private theorem no_clip {e x : ℝ} (he : e ∈ Set.Ioc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (-(9/10) : ℝ) 0) :
    damped e x = x + 117/4000 * e * synapticWriteGate (-1/2) 12 (-12) (-8) e x := by
  obtain ⟨hl,hh⟩ := synapticWriteGate_bounds (-1/2) 12 (-12) (-8) e x
  have pos := mul_pos he.1 hl
  have top := (mul_le_of_le_one_left hl.le he.2).trans hh.le
  obtain ⟨h₁,h₂⟩ := hx
  unfold damped update synapticTraceWrite
  rw [one_mul, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- Under the previous coefficients a positive piece of evidence
strictly widens every pair of distinct nonpositive admissible traces.
This is a finite difference result, without a derivative approximation. -/
theorem damped_expands {e x y : ℝ} (he : e ∈ Set.Ioc (0 : ℝ) 1)
    (hx : -(9/10) ≤ x) (hxy : x < y) (hy : y ≤ 0) :
    |damped e y - damped e x| > |y-x| := by
  rw [no_clip he ⟨hx.trans hxy.le, hy⟩, no_clip he ⟨hx, hxy.le.trans hy⟩]
  have zxy := z_increasing (show (0:ℝ) < 1/1000 by norm_num) hxy
  unfold z at zxy
  have inc : synapticWriteGate (-1/2) 12 (-12) (-8) e x <
      synapticWriteGate (-1/2) 12 (-12) (-8) e y := by
    unfold synapticWriteGate
    dsimp only
    rw [Real.sigmoid_lt_iff, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (hxy.le.trans hy) (by positivity) : x / (1 / 1000 + |x|) ≤ 0),
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy
        (by positivity) : y / (1 / 1000 + |y|) ≤ 0)]
    linarith [mul_pos (show 0 < 12 - 8*e by linarith [he.2]) (sub_pos.mpr zxy)]
  have strict := mul_lt_mul_of_pos_left inc (show 0 < 117/4000 * e by
    exact mul_pos (by norm_num) he.1)
  rw [abs_of_pos (sub_pos.mpr hxy)]
  exact lt_of_lt_of_le (by linarith : y-x < _) (le_abs_self _)

end
end NERVA.Token.WriteStability
