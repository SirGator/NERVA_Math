module

public import NERVA.Development.Complementary
public import Mathlib.Tactic.Linarith

/-!
# Local recruitment across two exposure histories

The first coordinate is activity at a candidate source. The second
coordinate is the paired response minus the free response. We split
one measured population in two. Network dynamics may differ across
histories. All identities concern the resulting observations.
-/

@[expose] public section

namespace NERVA.Development.Exposure
open ActivityFormation Complementary
noncomputable section

private theorem raw (xs : List Pair) :
    (xs.map Prod.fst).sum = (xs.length : ℝ) * (collect xs).mx ∧
    (xs.map Prod.snd).sum = (xs.length : ℝ) * (collect xs).my ∧
    (xs.map (fun p => p.1 * p.2)).sum =
      (collect xs).co + xs.length * (collect xs).mx * (collect xs).my := by
  obtain ⟨hn, hx, hy, hxy⟩ := accumulated xs empty
  change (collect xs).n = _ at hn
  change (collect xs).sx = _ at hx
  change (collect xs).sy = _ at hy
  change (collect xs).xy = _ at hxy
  simp only [empty, Window.xy, Window.sx, Window.sy, Nat.cast_zero,
    zero_mul, zero_add] at hn hx hy hxy
  rw [hn] at hx hy hxy
  exact ⟨hx.symm, hy.symm, hxy.symm⟩

def size (xs ys : List Pair) : ℝ := xs.length + (ys.length : ℝ)

def within (xs ys : List Pair) : ℝ := (collect xs).co + (collect ys).co

def between (xs ys : List Pair) : ℝ :=
  (xs.length : ℝ) * ys.length *
    ((collect xs).mx - (collect ys).mx) * ((collect xs).my - (collect ys).my)

/-- Population covariance is within/size + between/size². The cleared
identity remains true even for an empty stratum. -/
theorem pooled (xs ys : List Pair) :
    size xs ys * (collect (xs ++ ys)).co =
      size xs ys * within xs ys + between xs ys := by
  obtain ⟨ax, ay, axy⟩ := raw xs
  obtain ⟨bx, by', bxy⟩ := raw ys
  have h := centered (xs ++ ys)
  simp only [List.length_append, Nat.cast_add, List.map_append, List.sum_append,
    ax, ay, axy, bx, by', bxy] at h
  unfold size within between
  rw [h]
  ring

/-- Reordering already measured pairs cannot change the centered sum.
Changing the trajectory that produced them is a separate operation. -/
theorem permutation {xs ys : List Pair} (h : xs.Perm ys) :
    (collect xs).co = (collect ys).co := by
  by_cases hn : xs = []
  · subst xs
    have := h.length_eq.symm
    rw [List.eq_nil_of_length_eq_zero this]
  have hp : (0 : ℝ) < xs.length := by exact_mod_cast List.length_pos_iff.mpr hn
  apply mul_left_cancel₀ hp.ne'
  rw [centered, h.length_eq, centered, (h.map Prod.fst).sum_eq, (h.map Prod.snd).sum_eq,
    (h.map (fun p : Pair => p.1 * p.2)).sum_eq]

/-- q includes the regularizer and is measured on the entire window.
This test is for eligibility before competition and the slot budget. -/
theorem inhibitory {xs ys : List Pair} (hn : 0 < size xs ys)
    {q : ℝ} (hq : 0 < q) (τ : ℝ) :
    τ < score (-1) ((collect (xs ++ ys)).co / size xs ys) q ↔
    size xs ys * within xs ys + τ * (size xs ys)^2 * Real.sqrt q < -between xs ys := by
  unfold score
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr hq), ← mul_div_assoc, lt_div_iff₀ hn,
    ← mul_lt_mul_iff_right₀ hn, ← sub_lt_zero]
  have e := pooled xs ys
  constructor <;> intro h <;> linarith only [e,h]

theorem obstruction {xs ys : List Pair} (hn : 0 < size xs ys)
    {q τ : ℝ} (hq : 0 < q) (ht : 0 ≤ τ)
    (hx : 0 ≤ (collect xs).co) (hy : 0 ≤ (collect ys).co)
    (hb : 0 ≤ between xs ys) :
    score (-1) ((collect (xs ++ ys)).co / size xs ys) q ≤ τ := by
  rw [← not_lt, inhibitory hn hq]
  exact not_lt.mpr ((neg_nonpos.mpr hb).trans (add_nonneg
    (mul_nonneg hn.le (add_nonneg hx hy))
    (mul_nonneg (mul_nonneg ht (sq_nonneg _)) (Real.sqrt_nonneg _))))

def start : List Pair := [(0, 4/5), (1/5, 1)]
def running : List Pair := [(4/5, 0), (1, 1/5)]

/-- True moments of the two-pair example. The pooled variance of x
is 17/100. Both centered sums are strictly positive in isolation. -/
theorem example_moments :
    (collect start).co = 1/50 ∧ (collect running).co = 1/50 ∧
    (collect (start ++ running)).co / 4 = -3/20 ∧
    (collect ((start ++ running).map fun p => (p.1, p.1))).co / 4 = 17/100 := by
  norm_num [start, running, collect, empty, add]

theorem example_inhibition :
    1/1000000 < score (-1) ((collect (start ++ running)).co / 4) (1701/10000) := by
  rw [example_moments.2.2.1]
  unfold score
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have hs : Real.sqrt (1701/10000) ≤ 1 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  linarith

end
end NERVA.Development.Exposure
