import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! H112. Equal priors on two discrete laws. The lower bound concerns
the best decision on raw observations. A particular network may perform
worse. We use the sums of H111 directly so this file checks on its own.
The encoder is ideal real arithmetic on already averaged brightness. -/
namespace Research.TerminalChange
open Real
noncomputable section

variable {X : Type} {p q : X → ℝ}

def best (p q : X → ℝ) := ∑' x, max (p x) (q x) / 2

/-- Decide for the second hypothesis exactly when it has greater mass.
Ties go to the first hypothesis. -/
def choose (p q : X → ℝ) (x : X) : Bool := decide (p x < q x)

theorem larger_mass (p q : X → ℝ) :
    (∑' x, (p x * (if choose p q x = false then 1 else 0) +
            q x * (if choose p q x = true then 1 else 0))/2) = best p q := by
  apply tsum_congr
  intro x
  by_cases h : p x < q x
  · simp [choose, h, max_eq_right h.le]
  · simp [choose, h, max_eq_left (le_of_not_gt h)]

private theorem best_sum (ps : HasSum p 1) (qs : HasSum q 1) :
    HasSum (fun x => max (p x) (q x) / 2) (best p q) := by
  have sm := (((ps.add qs).summable.add (ps.sub qs).summable.abs).div_const 4)
  refine (sm.congr ?_).hasSum
  intro x
  change (p x + q x + |p x - q x|) / 4 = _
  rcases le_total (p x) (q x) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Shared conditional decisions, including abstentions. -/
theorem optimal (hp : 0 ≤ p) (hq : 0 ≤ q) (ps : HasSum p 1) (qs : HasSum q 1)
    (a b : X → ℝ) (votes : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ a x+b x ≤ 1) :
    (∑' x, (p x*a x + q x*b x)/2) ≤ best p q := by
  have dom (x : X) : (p x*a x + q x*b x)/2 ≤ max (p x) (q x)/2 := by
    obtain ⟨ha,hb,h⟩ := votes x
    let m := max (p x) (q x)
    have l : p x ≤ m := le_max_left _ _
    have r : q x ≤ m := le_max_right _ _
    change _ ≤ m / 2
    linarith [mul_le_mul_of_nonneg_right l ha, mul_le_mul_of_nonneg_right r hb,
      mul_le_mul_of_nonneg_left h ((hp x).trans l)]
  have nn (x : X) : 0 ≤ (p x*a x + q x*b x)/2 :=
    div_nonneg (add_nonneg (mul_nonneg (hp x) (votes x).1)
      (mul_nonneg (hq x) (votes x).2.1)) (by norm_num)
  have ss := best_sum ps qs
  exact hasSum_le dom (Summable.of_nonneg_of_le nn dom ss.summable).hasSum ss

theorem tv_identity (ps : HasSum p 1) (qs : HasSum q 1) :
    best p q = (1 + ∑' x, |p x-q x|/2)/2 := by
  have tv := ((ps.sub qs).summable.abs.div_const 2).hasSum
  have avg := (ps.add qs).div_const 2
  norm_num at avg
  apply (best_sum ps qs).unique
  refine ((avg.add tv).div_const 2).congr_fun ?_
  intro x
  change max (p x) (q x)/2 = ((p x + q x)/2 + |p x-q x|/2)/2
  rcases le_total (p x) (q x) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- The affinity is that of poisson_pair, segment and Pair.product in H111. -/
theorem poisson_lower (hp : 0 ≤ p) (hq : 0 ≤ q) (ps : HasSum p 1) (qs : HasSum q 1)
    {D : ℝ} (affinity : HasSum (fun x => √(p x) * √(q x)) (exp (-D/2))) :
    1 - exp (-D/2)/2 ≤ best p q := by
  have estimate (x : X) :
      (p x + q x)/2 ≤ max (p x) (q x)/2 + √(p x) * √(q x)/2 := by
    rcases le_total (p x) (q x) with h | h
    · rw [max_eq_right h]
      linarith [mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg (p x)),
        mul_self_sqrt (hp x)]
    · rw [max_eq_left h]
      linarith [mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg (q x)),
        mul_self_sqrt (hq x)]
  linarith [hasSum_le estimate ((ps.add qs).div_const 2)
    ((best_sum ps qs).add (affinity.div_const 2))]

theorem identical (ps : HasSum p 1) : best p p = 1/2 := by
  simp [tv_identity ps ps]

/-- ON and OFF on one channel. The first frame supplies no change. -/
def change (gain : ℝ) (previous : Option ℝ) (now : ℝ) : ℝ × ℝ :=
  let d := now - previous.getD now
  (max d 0 * gain, max (-d) 0 * gain)

@[simp] theorem cold (g a : ℝ) : change g none a = (0,0) := by
  simp [change]

@[simp] theorem still (g a : ℝ) : change g (some a) a = (0,0) := by
  simp [change]

/-- At each index the previous image is the current one in its own arm.
The frames a and b may be entirely different. Earlier input and carried
state can still contain evidence. -/
theorem still_blind (g : ℝ) (a b : X → ℝ) :
    (fun i => change g (some (a i)) (a i)) =
    (fun i => change g (some (b i)) (b i)) := by
  simp

/-- If one arm still shows the common preceding value, all mass in the
changed arm lies on just one polarity. This is a per-channel statement. -/
theorem one_unchanged {g : ℝ} (hg : 0 ≤ g) (a b : ℝ) :
    (√(change g (some a) a).1 - √(change g (some a) b).1)^2 +
    (√(change g (some a) a).2 - √(change g (some a) b).2)^2 = g * |b-a| := by
  rw [still]
  simp only [sqrt_zero, zero_sub, neg_sq, change, Option.getD_some]
  rw [sq_sqrt (mul_nonneg (le_max_right _ _) hg), sq_sqrt (mul_nonneg (le_max_right _ _) hg)]
  rcases le_total a b with h | h
  · have s := sub_nonneg.mpr h
    rw [max_eq_left s, max_eq_right (neg_nonpos.mpr s), abs_of_nonneg s]
    ring
  · have s := sub_nonpos.mpr h
    rw [max_eq_right s, max_eq_left (neg_nonneg.mpr s), abs_of_nonpos s]
    ring

/-- The change exponent above dominates brightness at the SAME gain.
Matching total event budgets may result in different gains. -/
theorem brightness_le {g a b : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√(g*a) - √(g*b))^2 ≤ g * |b-a| := by
  rw [sqrt_mul hg, sqrt_mul hg, ← mul_sub, mul_pow, sq_sqrt hg]
  apply mul_le_mul_of_nonneg_left _ hg
  rw [sub_sq, sq_sqrt ha, sq_sqrt hb]
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg a), mul_self_sqrt ha]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg b), mul_self_sqrt hb]

/-- At a fixed duration, the H111 exponent over one block of channels. -/
def exponent [Fintype X] (t : ℝ) (a b : X → ℝ) := ∑ i, (√(a i) - √(b i))^2 * t

theorem scale [Fintype X] (t : ℝ) (a b : X → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    exponent t (fun i => c * a i) (fun i => c * b i) = c * exponent t a b := by
  unfold exponent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sqrt_mul hc, sqrt_mul hc, ← mul_sub, mul_pow, sq_sqrt hc, mul_assoc]

/-- The two independent blocks receive half their respective full gains.
The second term covers all ON and OFF channels. -/
theorem mixed {Y : Type} [Fintype X] [Fintype Y] (t : ℝ) (a b : X → ℝ) (u v : Y → ℝ) :
    exponent t (fun i => (1/2) * a i) (fun i => (1/2) * b i) +
    exponent t (fun i => (1/2) * u i) (fun i => (1/2) * v i) =
    (exponent t a b + exponent t u v)/2 := by
  rw [scale t a b (by norm_num : (0 : ℝ) ≤ 1/2), scale t u v (by norm_num : (0 : ℝ) ≤ 1/2)]
  ring

/-- Equal ON/OFF rates in both cases leave exactly half the original
brightness exponent. This does not halve the success probability. -/
theorem mixed_same_change {Y : Type} [Fintype X] [Fintype Y] (t : ℝ) (a b : X → ℝ)
    (u : Y → ℝ) :
    exponent t (fun i => (1/2) * a i) (fun i => (1/2) * b i) +
    exponent t (fun i => (1/2) * u i) (fun i => (1/2) * u i) = exponent t a b / 2 := by
  rw [mixed]
  simp [exponent]

end
end Research.TerminalChange
