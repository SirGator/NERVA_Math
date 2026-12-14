import Mathlib

/-!
One excitatory connection is tested in isolated trials with the same
pre-arrival voltage and positive propagation gain. A weight at the required
value elicits a spike. The potentiation-only model uses the real-valued
soft landing of the native update and treats the requested gains as inputs.
-/
namespace Research.AutonomousAcquisition

theorem activation_iff_weight {background attenuation threshold weight : ℝ}
    (hAttenuation : 0 < attenuation) :
    threshold ≤ background + attenuation * weight ↔
      (threshold - background) / attenuation ≤ weight := by
  rw [div_le_iff₀ hAttenuation]
  constructor <;> intro h <;> linarith [mul_comm attenuation weight]

noncomputable def remainingStep (room gain : ℝ) : ℝ := room * Real.exp (-gain / room)

noncomputable def spikeOnly (required cap gain initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 =>
    let weight := spikeOnly required cap gain initial n
    if required ≤ weight then cap - remainingStep (cap - weight) gain else weight

/-- In the absence of another source of a postsynaptic learning event,
the originally weak contact cannot initiate its own spike-only update. -/
theorem spike_only_stays_weak {required cap gain initial : ℝ} (hWeak : initial < required)
    (n : ℕ) : spikeOnly required cap gain initial n = initial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spikeOnly, ih, not_le.mpr hWeak]

noncomputable def remaining (initialRoom : ℝ) (gain : ℕ → ℝ) : ℕ → ℝ
  | 0 => initialRoom
  | n + 1 => remainingStep (remaining initialRoom gain n) (gain n)

theorem remaining_pos {room : ℝ} (hRoom : 0 < room) (gain : ℕ → ℝ) (n : ℕ) :
    0 < remaining room gain n := by
  induction n with
  | zero => exact hRoom
  | succ n ih => exact mul_pos ih (Real.exp_pos _)

theorem remaining_le_initial {room : ℝ} (hRoom : 0 < room) {gain : ℕ → ℝ}
    (hGain : ∀ n, 0 ≤ gain n) (n : ℕ) : remaining room gain n ≤ room := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hExp : Real.exp (-gain n / remaining room gain n) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hGain n)) (remaining_pos hRoom gain n).le)
    exact (mul_le_of_le_one_right (remaining_pos hRoom gain n).le hExp).trans ih

/-- A positive lower bound on requests gives a geometric upper bound on
the remaining distance to the cap. The request itself may vary. -/
theorem remaining_geometric {room lower : ℝ} (hRoom : 0 < room) (hLower : 0 < lower)
    {gain : ℕ → ℝ} (hGain : ∀ n, lower ≤ gain n) (n : ℕ) :
    remaining room gain n ≤ room * Real.exp (-lower / room) ^ n := by
  induction n with
  | zero => simp [remaining]
  | succ n ih =>
    have hPos := remaining_pos hRoom gain n
    have hRemaining := remaining_le_initial hRoom (fun i => hLower.le.trans (hGain i)) n
    have hRate : lower / room ≤ gain n / remaining room gain n :=
      (div_le_div_of_nonneg_left hLower.le hPos hRemaining).trans
        (div_le_div_of_nonneg_right (hGain n) hPos.le)
    have hExp : Real.exp (-gain n / remaining room gain n) ≤ Real.exp (-lower / room) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]
      exact neg_le_neg hRate
    calc
      remaining room gain (n + 1) ≤ remaining room gain n * Real.exp (-lower / room) :=
        mul_le_mul_of_nonneg_left hExp hPos.le
      _ ≤ (room * Real.exp (-lower / room) ^ n) * Real.exp (-lower / room) :=
        mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = room * Real.exp (-lower / room) ^ (n + 1) := by rw [pow_succ, mul_assoc]

/-- A previously weak contact reaches the required weight in finite time
exactly when the required weight is strictly below the cap, provided a
positive request lower bound is supplied on every trial. This statement
uses the real update before finite-precision weight publication. -/
theorem reaches_iff_below_cap {initial required cap lower : ℝ}
    (hInitial : initial < cap) (hLower : 0 < lower) {gain : ℕ → ℝ}
    (hGain : ∀ n, lower ≤ gain n) :
    (∃ n, required ≤ cap - remaining (cap - initial) gain n) ↔ required < cap := by
  have hRoom := sub_pos.mpr hInitial
  constructor
  · rintro ⟨n, hn⟩
    linarith [remaining_pos hRoom gain n]
  · intro hRequired
    have hRatio : 0 < (cap - required) / (cap - initial) := div_pos (sub_pos.mpr hRequired) hRoom
    have hExp : Real.exp (-lower / (cap - initial)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hLower) hRoom)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hRatio hExp
    have bound := remaining_geometric hRoom hLower hGain n
    have hSmall := (lt_div_iff₀ hRoom).mp hn
    refine ⟨n, ?_⟩
    linarith [mul_comm (cap - initial) (Real.exp (-lower / (cap - initial)) ^ n)]

/-- Normalized pre-arrival voltage in the nonrefractory case. -/
noncomputable def voltageRequest (onset gain level : ℝ) : ℝ :=
  if onset < level ∧ level < 1 then gain * (level - onset) / (1 - onset) else 0

/-- A depolarization margin above the lower gate supplies the positivity
premise in the absence of a recent postsynaptic spike or refractory block. -/
theorem voltage_acquisition_iff {initial required cap onset gain margin : ℝ}
    (hInitial : initial < cap) (hOnset : onset < 1) (hGain : 0 < gain)
    (hMargin : 0 < margin) {level : ℕ → ℝ}
    (hVoltage : ∀ n, onset + margin ≤ level n ∧ level n < 1) :
    (∃ n, required ≤ cap - remaining (cap - initial)
      (fun i => voltageRequest onset gain (level i)) n) ↔ required < cap := by
  have hWidth := sub_pos.mpr hOnset
  have hLower := div_pos (mul_pos hGain hMargin) hWidth
  apply reaches_iff_below_cap hInitial hLower
  intro n
  obtain ⟨hAbove, hBelow⟩ := hVoltage n
  have hOpen : onset < level n := by linarith
  simp only [voltageRequest, hOpen, hBelow, and_self, ite_true]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) hGain.le) hWidth.le

end Research.AutonomousAcquisition
