import NERVA.Development.LocalDecorrelation

/-!
# Finite eligibility for two independent binary comparison cells

A comparison has a unique opposite state. Among h preceding independent
draws with probability t for that state, a rule accepting the nearest
match uses at most one pair. This is a calculation of the population
mass at a fixed time with a full history. It makes no independence
assumption about the *overlapping decisions* made at different times.
-/
namespace NERVA.Development.Eligibility
open NERVA.Development.LocalDecorrelation
noncomputable section

/-- At least one of the h previous independent observations matches. -/
def hit (t : ℝ) (h : ℕ) := 1 - (1-t)^h

theorem next (t : ℝ) (h : ℕ) : hit t (h+1) = hit t h + (1-t)^h*t := by
  unfold hit
  rw [pow_succ]
  ring

/-- The mutually exclusive masses for the age of the closest match. -/
theorem closest (t : ℝ) (h : ℕ) :
    ∑ i ∈ Finset.range h, (1-t)^i*t = hit t h := by
  induction h with
  | zero => simp [hit]
  | succ h ih => rw [Finset.sum_range_succ, ih, next]

theorem more {t : ℝ} (low : 0 ≤ t) (high : t ≤ 1) (h : ℕ) :
    hit t h ≤ hit t (h+1) := by
  rw [next]
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (sub_nonneg.mpr high) h) low)

theorem at_most_all {t : ℝ} (low : 0 ≤ t) (high : t ≤ 1) (h : ℕ) :
    hit t h ≤ h*t := by
  induction h with
  | zero => simp [hit]
  | succ h ih =>
    rw [next, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (mul_le_of_le_one_left low
      (pow_le_one₀ (sub_nonneg.mpr high) (sub_le_self 1 low)))

/-- Unconditional mass of the unordered pair of opposite states with
probabilities a and b. Both current-to-previous directions count. -/
def either (a b : ℝ) (h : ℕ) := a*hit b h + b*hit a h

def singles (p q : ℝ) (h : ℕ) := either (p*(1-q)) ((1-p)*q) h
def joint (p q : ℝ) (h : ℕ) := either (p*q) ((1-p)*(1-q)) h
def share (p q : ℝ) (h : ℕ) :=
  singles p q h / (singles p q h + joint p q h)

theorem adjacent (p q : ℝ) :
    singles p q 1 = joint p q 1 ∧ singles p q 1 + joint p q 1 = changeRate p q := by
  rw [rate]
  constructor <;> simp only [singles, joint, either, hit, pow_one] <;> ring

/-- A longer choice can change the relative occurrence of the two kinds
of pair, despite still balancing both individual comparison signals. -/
theorem two_bias (p q : ℝ) :
    singles p q 2 - joint p q 2 = p*(1-p)*q*(1-q)*(1-2*p)*(1-2*q) := by
  unfold singles joint either hit
  ring

theorem two_total (p q : ℝ) :
    singles p q 2 + joint p q 2 = 7*(p*(1-p)*q*(1-q)) := by
  unfold singles joint either hit
  ring

theorem two_share {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) :
    share p q 2 = 1/2 + (1-2*p)*(1-2*q)/14 := by
  have pos := mul_pos (mul_pos (mul_pos hp (sub_pos.mpr hp')) hq) (sub_pos.mpr hq')
  unfold share
  rw [two_total]
  apply (div_eq_iff (mul_pos (by norm_num : (0:ℝ) < 7) pos).ne').mpr
  unfold singles either hit
  ring

theorem opposite_skews :
    share (1/16) (1/16) 2 = 71/128 ∧ share (1/16) (15/16) 2 = 57/128 := by
  norm_num [share, singles, joint, either, hit]

/-- Counting every matching lag, including ties in the same window,
preserves equal *expected masses*. It also reuses endpoints. -/
def allPairs (p q : ℝ) (h : ℕ) (x y : Bool) :=
  ∑ _ ∈ Finset.range h, changeMass p q x y

theorem all_lags (p q : ℝ) (h : ℕ) (x y : Bool) :
    allPairs p q h x y = h*(p*(1-p)*q*(1-q)) := by
  simp [allPairs, symmetry]

/-- Under the ideal fixed point from LocalDecorrelation the proportion
of single-to-single pairs fixes the margin at a threshold equal to the
activity target. This does not claim that training reaches this point. -/
theorem margin {r a b c ρ : ℝ} (hr : 0 < r) (hs : r < 1) (hρ : 0 < ρ)
    (hm : r*(a+b)/2 + (1-r)*c/2 = ρ)
    (ha : r*a/2 + (1-r)*c/2 = ρ/2)
    (hb : r*b/2 + (1-r)*c/2 = ρ/2) :
    a - ρ = (1-r)*ρ/r ∧ ρ < a ∧ ρ < b ∧ c = 0 := by
  obtain ⟨eq,ab,zero⟩ := paired_changes hr hs hm ha hb
  have h : a - ρ = (1-r)*ρ/r := by
    apply (eq_div_iff hr.ne').mpr
    linarith
  have pos := div_pos (mul_pos (sub_pos.mpr hs) hρ) hr
  exact ⟨h,by linarith, by linarith,zero⟩

end
end NERVA.Development.Eligibility
