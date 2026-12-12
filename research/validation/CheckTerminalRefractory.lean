import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! H113. The pathwise bound uses only integer times and minimum spacing.
The rate comparison concerns the algebraic approximation used for an
external threshold. It makes no claim about the finite-window mean of
the native generator, its initial state, or classification accuracy. -/
namespace Research.TerminalRefractory

/-- Only indices 0 through n−1 of the time sequence are read. Times in
the window (0,T] are positive. Exact gaps H and a final spike at T count. -/
def spaced (time : ℕ → ℕ) (n T H : ℕ) : Prop :=
  (∀ i, i < n → 0 < time i ∧ time i ≤ T) ∧
  (∀ i, i + 1 < n → time i + H ≤ time (i + 1))

theorem count_le {time : ℕ → ℕ} {n T H : ℕ} (hH : 0 < H) (h : spaced time n T H) :
    n ≤ (T + H - 1) / H := by
  have lower (i : ℕ) (hi : i < n) : 1 + i * H ≤ time i := by
    induction i with
    | zero => simpa using Nat.succ_le_of_lt (h.1 0 hi).1
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact le_trans (Nat.add_le_add_right (ih (by omega)) H) (h.2 i hi)
  rw [Nat.le_div_iff_mul_le hH]
  cases n with
  | zero => simp
  | succ k =>
    have last := (lower k (Nat.lt_succ_self k)).trans (h.1 k (Nat.lt_succ_self k)).2
    rw [Nat.succ_mul]
    omega

theorem motor_window {time : ℕ → ℕ} {n : ℕ} (h : spaced time n 320000 1000) :
    n ≤ 320 := count_le (by decide) h

theorem one_bin {time : ℕ → ℕ} {n : ℕ} (h : spaced time n 10000 1000) :
    n ≤ 10 := count_le (by decide) h

/-- A witness that the bound from spacing alone is sharp. -/
theorem sharp : spaced (fun i => (i+1)*1000) 320 320000 1000 := by
  constructor <;> intro i hi <;> dsimp <;> omega

noncomputable section

/-- Approximate output rate with t in seconds and r in Hz. -/
def rate (t r : ℝ) := r / (1 + t*r)

variable {t r s : ℝ}

private theorem denom (ht : 0 ≤ t) (hr : 0 ≤ r) : 0 < 1 + t*r :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht hr)

theorem difference (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    rate t r - rate t s = (r - s) / ((1+t*r)*(1+t*s)) := by
  unfold rate
  rw [div_sub_div _ _ (denom ht hr).ne' (denom ht hs).ne']
  congr 1
  ring

theorem increasing (ht : 0 ≤ t) (hr : 0 ≤ r) (h : r < s) : rate t r < rate t s := by
  have hs := le_trans hr h.le
  rw [← sub_pos, difference ht hs hr]
  exact div_pos (sub_pos.mpr h) (mul_pos (denom ht hs) (denom ht hr))

theorem contraction (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |rate t r - rate t s| ≤ |r - s| := by
  rw [difference ht hr hs, abs_div, abs_of_pos (mul_pos (denom ht hr) (denom ht hs))]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (mul_nonneg ht hr)) (le_add_of_nonneg_right (mul_nonneg ht hs)))

theorem strict_contraction (ht : 0 < t) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r ≠ s) :
    |rate t r - rate t s| < |r - s| := by
  rw [difference ht.le hr hs, abs_div,
    abs_of_pos (mul_pos (denom ht.le hr) (denom ht.le hs))]
  apply div_lt_self (abs_pos.mpr (sub_ne_zero.mpr h))
  have pos : 0 < t * (r + s) := mul_pos ht (by rcases lt_or_gt_of_ne h with h | h <;> linarith)
  nlinarith [mul_nonneg (mul_nonneg ht.le hr) (mul_nonneg ht.le hs)]

/-- Signed contribution toward the alternative with higher rate. -/
def vote (a b count : ℝ) : ℝ :=
  if a < b then count else if b < a then -count else 0

/-- With both rates at or above the same cap, the signed observer
ignores this channel for every count. Two independent draws may differ. -/
theorem clipped {cap : ℝ} (hr : cap ≤ r) (hs : cap ≤ s) (t count : ℝ) :
    min r cap = min s cap ∧
    rate t (min r cap) = rate t (min s cap) ∧
    vote (min r cap) (min s cap) count = 0 := by
  simp [min_eq_right hr, min_eq_right hs, vote]

end
end Research.TerminalRefractory
