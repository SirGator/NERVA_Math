import Mathlib

/-!
The reference motor cells start at rest, with rest set to zero.
Between successive input batches a passive membrane multiplies its state
by a nonnegative factor. The recurrence follows the trajectory up to the
first threshold crossing. Refractory input can be represented by a zero
increment. The model assumes no autonomous drive or modulation.
-/
namespace Research.SpatialTissueMotor

def potential (initial : ℝ) (leak input : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => leak n * potential initial leak input n + input n

theorem potential_nonpositive {initial : ℝ} {leak input : ℕ → ℝ}
    (hInitial : initial ≤ 0) (hLeak : ∀ n, 0 ≤ leak n)
    (hInput : ∀ n, input n ≤ 0) (n : ℕ) :
    potential initial leak input n ≤ 0 := by
  induction n with
  | zero => exact hInitial
  | succ n ih =>
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hLeak n) ih) (hInput n)

/-- Every input batch stays below a positive threshold if all increments
are nonpositive. Additional time spent waiting for input cannot create a spike. -/
theorem silent {initial threshold : ℝ} {leak input : ℕ → ℝ}
    (hInitial : initial ≤ 0) (hLeak : ∀ n, 0 ≤ leak n)
    (hInput : ∀ n, input n ≤ 0) (hThreshold : 0 < threshold) (n : ℕ) :
    potential initial leak input n < threshold :=
  lt_of_le_of_lt (potential_nonpositive hInitial hLeak hInput n) hThreshold

/-- For the direct control at rest, a single accepted input reaches the
threshold exactly when its amplitude does. -/
theorem first_batch_from_rest (leak input : ℕ → ℝ) (threshold : ℝ) :
    threshold ≤ potential 0 leak input 1 ↔ threshold ≤ input 0 := by
  simp [potential]

/-- The sum of the positive batch increments bounds the possible passive
response from rest, including for a distant association cell. -/
def positiveBudget (input : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => positiveBudget input n + max 0 (input n)

theorem positiveBudget_nonnegative (input : ℕ → ℝ) (n : ℕ) :
    0 ≤ positiveBudget input n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg ih (le_max_left 0 (input n))

theorem passive_crossing_requires_positive_budget
    {initial threshold : ℝ} {leak input : ℕ → ℝ}
    (hInitial : initial ≤ 0) (hLeak : ∀ n, leak n ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hCrossing : threshold ≤ potential initial leak input n) :
    threshold ≤ positiveBudget input n := by
  have hBound (k : ℕ) : potential initial leak input k ≤ positiveBudget input k := by
    induction k with
    | zero => exact hInitial
    | succ k ih =>
        have hDecay : leak k * potential initial leak input k ≤ positiveBudget input k := by
          calc
            _ ≤ leak k * positiveBudget input k := mul_le_mul_of_nonneg_left ih (hLeak k).1
            _ ≤ 1 * positiveBudget input k :=
              mul_le_mul_of_nonneg_right (hLeak k).2 (positiveBudget_nonnegative input k)
            _ = positiveBudget input k := one_mul _
        exact add_le_add hDecay (le_max_right 0 (input k))
  exact hCrossing.trans (hBound n)

/-- A nonnegative common pulse can elicit a spike from the larger
pre-pulse state while leaving the smaller one subthreshold exactly under
these two strict inequalities. This is a one-batch condition. -/
theorem common_input_distinguishes {smaller larger threshold : ℝ} :
    (∃ pulse : ℝ, 0 ≤ pulse ∧ smaller + pulse < threshold ∧
      threshold ≤ larger + pulse) ↔ smaller < threshold ∧ smaller < larger := by
  constructor
  · rintro ⟨pulse, hp, hs, hl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs, hlt⟩
    by_cases h : threshold ≤ larger
    · exact ⟨0, le_rfl, by simpa using hs, by simpa using h⟩
    · refine ⟨threshold - larger, by linarith [lt_of_not_ge h], ?_, ?_⟩
      · linarith
      · linarith

/-- Potential after three equal, equally spaced pulses at rest, before
any threshold crossing or reset. -/
theorem three_equal_pulses (retention pulse : ℝ) :
    potential 0 (fun _ => retention) (fun _ => pulse) 3 =
      pulse * (1 + retention + retention ^ 2) := by
  simp [potential]
  ring

/-- Local threshold offset after repeated spikes with a constant fraction
of the previous offset retained between spikes. -/
theorem threshold_offset_geometric (retention gain : ℝ) (n : ℕ) :
    (1 - retention) * potential 0 (fun _ => retention) (fun _ => gain) n =
      gain * (1 - retention ^ n) := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
      calc
        _ = retention * ((1 - retention) *
            potential 0 (fun _ => retention) (fun _ => gain) n) +
            (1 - retention) * gain := by
          simp only [potential]
          ring
        _ = gain * (1 - retention ^ (n + 1)) := by
          rw [ih, pow_succ]
          ring

/-- If each gap retains at least the stated fraction, the constant-gap
model gives a lower bound on the offset for any sequence of shorter gaps. -/
theorem threshold_offset_at_least_constant {retention : ℝ} (hRetention : 0 ≤ retention)
    {gain : ℝ} (hGain : 0 ≤ gain) {actual : ℕ → ℝ}
    (hActual : ∀ i, retention ≤ actual i) (n : ℕ) :
    potential 0 (fun _ => retention) (fun _ => gain) n ≤
      potential 0 actual (fun _ => gain) n := by
  have hNonnegative (k : ℕ) :
      0 ≤ potential 0 (fun _ => retention) (fun _ => gain) k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg (mul_nonneg hRetention ih) hGain
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      exact add_le_add
        ((mul_le_mul_of_nonneg_right (hActual n) (hNonnegative n)).trans
          (mul_le_mul_of_nonneg_left ih (hRetention.trans (hActual n))))
        (le_refl gain)

/-- Passive evolution between input batches under constant intrinsic drive.
The equilibrium already includes the current times the membrane time constant. -/
def biasedPotential (equilibrium initial : ℝ) (retention input : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => equilibrium +
      retention n * (biasedPotential equilibrium initial retention input n - equilibrium) + input n

theorem biasedPotential_shift (equilibrium initial : ℝ) (retention input : ℕ → ℝ) (n : ℕ) :
    biasedPotential equilibrium initial retention input n =
      equilibrium + potential (initial - equilibrium) retention input n := by
  induction n with
  | zero => simp [biasedPotential, potential]
  | succ n ih =>
      simp only [biasedPotential, potential, ih, add_sub_cancel_left]
      ring

/-- A subthreshold equilibrium cannot create an initial spike from a
lower potential under passive evolution and nonpositive input batches. -/
theorem subthreshold_bias_silent {equilibrium initial threshold : ℝ}
    {retention input : ℕ → ℝ}
    (hInitial : initial ≤ equilibrium) (hThreshold : equilibrium < threshold)
    (hRetention : ∀ n, 0 ≤ retention n) (hInput : ∀ n, input n ≤ 0) (n : ℕ) :
    biasedPotential equilibrium initial retention input n < threshold := by
  rw [biasedPotential_shift]
  have hDeviation := potential_nonpositive (sub_nonpos.mpr hInitial) hRetention hInput n
  linarith

end Research.SpatialTissueMotor
