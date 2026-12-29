module

public import NERVA.Dynamics.PulseOrder

/-!
# A change of baseline can reverse the order signal

q and p are the unforced and driven transition of one receptor over
one period. The comparison is made at the same end time. The sign
of the contrast need not match the decay *after* a pulse. Only the
quiet trajectory needs to satisfy the quantitative assumptions.
-/

@[expose] public section
namespace NERVA.Dynamics.QuietOnset

open CellUpdate
noncomputable section

variable (q p : ℝ → ℝ)

/-- First pulse minus second pulse, allowing an arbitrary baseline. -/
def contrast (s : ℝ) := q (p s) - p (q s)

def before (s : ℝ) := p s - p (q s)
def after (s : ℝ) := q (p s) - p s

theorem split (s : ℝ) : contrast q p s = before q p s + after q p s := by
  unfold contrast before after
  ring

theorem at_rest {s : ℝ} (h : q s = s) : contrast q p s = after q p s := by
  simp [contrast,after,h]

/-- In particular, even if a pulse subsequently decays, earlier
stimulation gives a larger response exactly above this threshold. -/
theorem reversal_iff (s : ℝ) : 0 < contrast q p s ↔ -after q p s < before q p s := by
  rw [split]
  constructor <;> intro h <;> linarith

/-- Connect the signed decomposition to the measured, bias-free
cell model. The gap in PulseOrder uses the opposite sign. -/
theorem at_zero (r a c m z : ℝ) :
    contrast (step r a c m 0 0) (step r a c m 0 z) 0 =
      -PulseOrder.gap r a c m z := by
  simp [contrast,PulseOrder.gap]

/-- Blocking a further drop of the baseline by warming up under
zero input. The hypothesis only needs to hold along the trajectory. -/
theorem quiet_bound (s : ℕ → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (shrink : ∀ n : ℕ, |s (n+2) - s (n+1)| ≤ k * |s (n+1) - s n|) (n : ℕ) :
    |s (n+1) - s n| ≤ k^n * |s 1 - s 0| := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (shrink n).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hk

/-- Bound the contribution of the pre-pulse trajectory. No rate of
contraction or pulse sensitivity is assumed for other states. -/
theorem transient (s : ℕ → ℝ) (march : ∀ n, s (n+1) = q (s n))
    {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L)
    (shrink : ∀ n : ℕ, |s (n+2) - s (n+1)| ≤ k * |s (n+1) - s n|)
    (sensitivity : ∀ n : ℕ, |p (s (n+1)) - p (s n)| ≤ L * |s (n+1) - s n|)
    (n : ℕ) :
    |contrast q p (s n) - after q p (s n)| ≤ L * (k^n * |s 1 - s 0|) := by
  rw [split, add_sub_cancel_right]
  unfold before
  rw [← march n, abs_sub_comm]
  exact (sensitivity n).trans (mul_le_mul_of_nonneg_left (quiet_bound s hk shrink n) hL)

/-- A positive gap larger than the transient bound is incompatible
with decay at that baseline. This is a finite-time test. -/
theorem no_decay {s B : ℝ} (h : |contrast q p s - after q p s| ≤ B)
    (large : B < contrast q p s) : p s < q (p s) := by
  have upper := (abs_le.mp h).2
  unfold after at upper
  linarith

end
end NERVA.Dynamics.QuietOnset
