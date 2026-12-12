import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! E8d. Relative model times in microseconds for the guided windows.
The trial protocol in research/echo/E8d.md has no preceding text input.
At lag 600 this matters because the cue is scheduled at time zero.

Sources in NERVA_Modell/research are examples/echo/lesson.rs (guided
choice and conditional copy) and examples/echo.rs (two ports, delays
and neuron parameters). NERVA uses a strict refractory check in
src/core/dynamics.rs and strict age bounds in src/development/confirmed.rs
and src/learning/arrival_confirmation.rs. This is a calculation on those parameters.
Actual spikes, available edges, choices and weight changes require evidence
from the recording. The experiment keeps the blind cue fixed at 300.
-/
namespace Research.EchoSpacing

def lags : List ℕ := [50, 150, 300, 450, 600]
def cue (lag : ℕ) := 600 - lag
def arrival (spike : ℕ) := spike + 10

theorem limits : ∀ t ∈ lags, 0 < t ∧ t ≤ 600 := by decide

/-- Both afferents have the same delay. The anchor arrives at 730 if a
chosen motor port is copied at 720. The decision includes arrivals at 610. -/
def eligible (spike : ℕ) :=
  arrival spike < arrival 720 ∧ arrival 720 < arrival spike + 800

theorem schedule {lag : ℕ} (h : lag ∈ lags) :
    cue lag < 600 ∧ arrival (cue lag) + lag = 610 ∧ arrival 600 = 610 ∧
    610 < 720 ∧ arrival 720 = 730 ∧
    arrival 720 - arrival (cue lag) = 120 + lag ∧ arrival 720 - arrival 600 = 120 ∧
    eligible (cue lag) ∧ eligible 600 ∧ ¬ eligible 8000 := by
  obtain ⟨_, _⟩ := limits lag h
  unfold eligible arrival cue
  omega

/-- Cue time, decay until motor readout, lead over the copy at the motor. -/
theorem offsets :
    lags.map (fun t => (cue t, 610 - arrival (cue t), arrival 720 - arrival (cue t))) =
      [(550, 50, 170), (450, 150, 270), (300, 300, 420), (150, 450, 570),
       (0, 600, 720)] := by decide

/-- The sensor must actually have spiked at the cue. A mask alone does
not certify a spike. At exactly 1000 the refractory period has ended. -/
theorem blocked_iff (first lag : ℕ) :
    first + lag < first + 1000 ↔ lag < 1000 := by omega

section Sensors
variable {Sensor : Type} [DecidableEq Sensor]

/-- Earlier spikes and later channels that would fire without this
refractory interval. Other causes of silence are outside this calculation. -/
def late (fired shown : Finset Sensor) (lag : ℕ) :=
  shown.filter fun i => i ∉ fired ∨ cue lag + 1000 ≤ 600

theorem shared (fired shown : Finset Sensor) {lag : ℕ} (h : lag ∈ lags) :
    600 < cue lag + 1000 ∧ late fired shown lag = shown \ fired ∧
    (late fired shown lag).card + fired.card = (shown ∪ fired).card := by
  have short : 600 < cue lag + 1000 := by
    have bound := (limits lag h).2
    have blocked := (blocked_iff (cue lag) lag).mpr (by omega)
    rwa [show cue lag + lag = 600 from Nat.sub_add_cancel bound] at blocked
  have eq : late fired shown lag = shown \ fired := by
    ext i
    simp [late, short.not_ge]
  exact ⟨short, eq, eq ▸ Finset.card_sdiff_add_card shown fired⟩

end Sensors

/-! An ideal two-volley comparison. Fix the effective cue and late sums
at each motor, with zero carry, no reset, zero equilibrium and no other
input. NERVA's src/math/decay.rs uses f32 arithmetic. Real exponentials
below describe the exact model and do not certify its rounding. The sums
can change across training windows as learning or the input images change.
-/
noncomputable def gain (lag : ℕ) : ℝ := Real.exp (-(lag : ℝ) / 300)
noncomputable def drive (lag : ℕ) (early later : ℝ) := gain lag * early + later

theorem gain_pos (lag : ℕ) : 0 < gain lag := Real.exp_pos _

theorem gain_decreases : StrictAnti gain := by
  intro i j h
  apply Real.exp_lt_exp.mpr
  have h' : (i : ℝ) < j := by exact_mod_cast h
  linarith

/-- A common positive factor preserves the cue-only ranking. It need
not preserve passage through the separate strict 0.25 action threshold. -/
theorem cue_only (lag : ℕ) (a b : ℝ) :
    drive lag a 0 > drive lag b 0 ↔ a > b := by
  simp only [drive, add_zero, gt_iff_lt, mul_lt_mul_iff_right₀ (gain_pos lag)]

/-- The example contributes only through channels still able to fire.
An early advantage must beat the late disadvantage after attenuation. -/
theorem rank (lag : ℕ) (a b u v : ℝ) :
    drive lag b v < drive lag a u ↔ v - u < gain lag * (a - b) := by
  unfold drive
  rw [mul_sub]
  constructor <;> intro <;> linarith

/-- Sufficient margins for a strict winner above threshold in the presence
of bounded numerical errors. An error budget is a hypothesis. -/
theorem measured_choice {a b x y ε : ℝ}
    (low : a - ε ≤ x) (high : y ≤ b + ε)
    (peak : 1 / 4 + ε < a) (gap : b + 2 * ε < a) :
    1 / 4 < x ∧ y < x := by constructor <;> linarith

private theorem half : 1 / 2 < gain 150 ∧ gain 300 < 1 / 2 := by
  constructor
  · have h := Real.add_one_lt_exp (x := -(150 : ℝ) / 300) (by norm_num)
    unfold gain
    norm_num at h ⊢
    exact h
  · unfold gain
    rw [neg_div, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    have h := Real.add_one_lt_exp (x := (300 : ℝ) / 300) (by norm_num)
    norm_num at h ⊢
    linarith

/-- Synthetic fixed sums. One motor receives 1 at the cue, its rival
receives 1/2 at the example. Both winning values exceed the action floor. -/
theorem reversal :
    (∀ lag ∈ lags, lag ≤ 150 → 1 / 4 < drive lag 0 (1 / 2) ∧
      drive lag 0 (1 / 2) < drive lag 1 0) ∧
    (∀ lag ∈ lags, 300 ≤ lag → 1 / 4 < drive lag 0 (1 / 2) ∧
      drive lag 1 0 < drive lag 0 (1 / 2)) := by
  simp only [drive, mul_zero, zero_add, mul_one, add_zero]
  constructor
  · intro lag _ h
    exact ⟨by norm_num, half.1.trans_le (gain_decreases.antitone h)⟩
  · intro lag _ h
    exact ⟨by norm_num, (gain_decreases.antitone h).trans_lt half.2⟩

/-- Reduced to the same unit cue alone, the ideal response can fall below
threshold without changing the order of the two motor potentials. -/
theorem loss_of_action :
    1 / 4 < drive 150 1 0 ∧ drive 600 0 0 < drive 600 1 0 ∧ drive 600 1 0 < 1 / 4 := by
  have twice : gain 600 = gain 300 * gain 300 := by
    unfold gain
    rw [← Real.exp_add]
    norm_num
  simp only [drive, mul_zero, mul_one, add_zero]
  refine ⟨by linarith [half.1], gain_pos _, ?_⟩
  rw [twice]
  have left := mul_lt_mul_of_pos_left half.2 (gain_pos 300)
  linarith [half.2]

end Research.EchoSpacing
