import NERVA.Development.Sensitivity
import NERVA.Dynamics.TraceStability

/-!
# Re-adapting an afferent after an arbitrary change in input gain

Use half of the relative slope of the outgoing transfer at the receiver.
The update can be evaluated without division by a small gate. The original
slope and its rescaled version agree to first order at the maximum.
This bound applies on either side of the maximum, even after a jump.
-/
namespace NERVA.Development.Recovery
open Real NERVA.Dynamics.DriveRange NERVA.Development.Sensitivity
noncomputable section

/-- Local contribution before multiplication by the incoming release. -/
def correction (u : ℝ) := (1-u/2*(1-sigmoid (2-u/2)))/2

theorem relation (u : ℝ) :
    rate u = 2 * sigmoid (2-u/2) * correction u := by
  rw [rate, (slope u).deriv, correction]
  ring

/-- The different recovery rates after large jumps cannot be explained
by a larger linearized learning rate at the equilibrium. -/
theorem tangent :
    HasDerivAt correction (-((1:ℝ)/4)) 4 ∧ HasDerivAt rate (-((1:ℝ)/4)) 4 := by
  have x := (hasDerivAt_id' (4:ℝ)).div_const 2
  have a := HasDerivAt.comp (h:=fun u:ℝ => 2-u/2) (4:ℝ)
    (hasDerivAt_sigmoid _) (x.const_sub 2)
  have c := ((x.mul (a.const_sub 1)).const_sub 1).div_const 2
  have hc : HasDerivAt correction (-((1:ℝ)/4)) 4 := by
    norm_num [Function.comp_apply] at c
    exact c
  refine ⟨hc, ?_⟩
  rw [show rate = fun u => 2 * sigmoid (2-u/2) * correction u from funext relation]
  have d := (a.const_mul 2).mul hc
  norm_num [Function.comp_apply, correction] at d
  exact d

/-- A secant of the sigmoid supplies the same coefficient for a small
or large jump. Although the activity has no upper bound, u*t ≤ 2. -/
theorem factor {u : ℝ} (hu : 0 ≤ u) :
    ∃ c : ℝ, c ∈ Set.Icc (1/8) (3/8) ∧ correction u = c * (4-u) := by
  obtain ⟨t, ⟨ht, ht'⟩, eq⟩ :=
    NERVA.Dynamics.TraceStability.sigmoid_segment (2-u/2) 0
  rw [sigmoid_zero] at eq
  have up : u*t ≤ 2 := by nlinarith [sigmoid_pos (2-u/2)]
  refine ⟨(1+u*t)/8, ⟨?_, ?_⟩, ?_⟩
  · linarith [mul_nonneg hu ht]
  · linarith
  · unfold correction
    linarith [congrArg (fun z : ℝ => u*z) eq]

def adapt (w x p ε : ℝ) := w + p*x*correction (w*x) / (p*x^2+ε)

@[simp] theorem silent (w x ε : ℝ) : adapt w x 0 ε = w := by simp [adapt]

theorem transfer (w x p ε : ℝ) :
    adapt w x p ε * x = w*x + fraction x p ε * correction (w*x) := by
  unfold adapt fraction
  ring

/-- No overshoot, and a contraction in the presence of positive release.
The contraction factor is 1 for a completely silent window. -/
theorem step {w x p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) (lo : 0 ≤ w*x) :
    adapt w x p ε * x ∈ Set.Icc (min (w*x) 4) (max (w*x) 4) ∧
    |adapt w x p ε * x - 4| ≤ (1-fraction x p ε/8)*|w*x-4| := by
  obtain ⟨c, ⟨hc, hc'⟩, eq⟩ := factor lo
  obtain ⟨f, f'⟩ := between (x:=x) hp hε
  have h : 0 ≤ fraction x p ε * c := mul_nonneg f (by linarith)
  have h' : fraction x p ε * c ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hc' f]
  rw [transfer, eq, ← mul_assoc]
  constructor
  · rcases le_total (w*x) 4 with a|a
    · rw [min_eq_left a, max_eq_right a]
      exact ⟨le_add_of_nonneg_right (mul_nonneg h (by linarith)),
        by linarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr a)]⟩
    · rw [min_eq_right a, max_eq_left a]
      constructor <;> linarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr a),
        mul_nonneg h (sub_nonneg.mpr a)]
  · rw [show w*x+fraction x p ε*c*(4-w*x)-4 = (1-fraction x p ε*c)*(w*x-4) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr h')]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hc f]) (abs_nonneg _)

theorem invariant {w x p ε cap : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) (hx : 0 < x)
    (hw : w ∈ Set.Icc 0 cap) (hc : 4 ≤ cap*x) :
    adapt w x p ε ∈ Set.Icc 0 cap := by
  have nonneg := mul_nonneg hw.1 hx.le
  obtain ⟨⟨a, b⟩, _⟩ := step hp hε nonneg
  constructor
  · apply le_of_mul_le_mul_right _ hx
    rw [zero_mul]
    exact (le_min nonneg (by norm_num)).trans a
  · exact le_of_mul_le_mul_right
      (b.trans (max_le (mul_le_mul_of_nonneg_right hw.2 hx.le) hc)) hx

/-- Absolute error accumulated between two jumps. The next interval can
start from the terminal weight, no constraint on the previous x is used. -/
def evolve (x ε : ℝ) (w : ℝ) : List ℝ → ℝ
  | [] => w
  | p :: ps => evolve x ε (adapt w x p ε) ps

theorem trajectory {x ε cap : ℝ} (hx : 0 < x) (hε : 0 < ε) (hc : 4 ≤ cap*x)
    (ps : List ℝ) (valid : ∀ p ∈ ps, 0 ≤ p) {w : ℝ} (hw : w ∈ Set.Icc 0 cap) :
    evolve x ε w ps ∈ Set.Icc 0 cap ∧
    |evolve x ε w ps * x - 4| ≤ retention x ε ps * |w*x-4| := by
  induction ps generalizing w with
  | nil => simp [retention, evolve, hw]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp valid
    obtain ⟨mem, bound⟩ := ih ht (invariant hp hε hx hw hc)
    have r := (Sensitivity.trajectory (x:=x) (w:=0) hε ps ht
      (by simp) (by norm_num)).1
    refine ⟨mem, bound.trans ?_⟩
    rw [retention, mul_comm (1 - _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (step hp hε (mul_nonneg hw.1 hx.le)).2 r.le

/-- A second interval inherits the remaining error from the first and
a term bounded by the channel jump and the allowed weight cap. -/
theorem jump {w x y ε cap : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hε : 0 < ε) (cx : 4 ≤ cap*x) (cy : 4 ≤ cap*y)
    (ps qs : List ℝ) (vp : ∀ p ∈ ps, 0 ≤ p) (vq : ∀ q ∈ qs, 0 ≤ q)
    (hw : w ∈ Set.Icc 0 cap) :
    |evolve y ε (evolve x ε w ps) qs * y - 4| ≤
      retention y ε qs * (retention x ε ps * |w*x-4| + cap * |y-x|) := by
  obtain ⟨mem, h⟩ := trajectory hx hε cx ps vp hw
  have bound := (trajectory hy hε cy qs vq mem).2
  have r := (Sensitivity.trajectory (x:=y) (w:=0) hε qs vq (by simp) (by norm_num)).1
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ r.le
  set z := evolve x ε w ps
  rw [show z*y-4 = (z*x-4) + z*(y-x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg mem.1]
  exact add_le_add h (mul_le_mul_of_nonneg_right mem.2 (abs_nonneg _))

end
end NERVA.Development.Recovery
