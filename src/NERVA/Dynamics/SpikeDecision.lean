import NERVA.Dynamics.Decay

/-!
# Spike decisions across successive windows

One event advances a passive trace by its elapsed time and increments
it by one if the cell spikes. Include a final silent event up to the
observation time. Times and spike decisions are facts about an observed
trajectory. Changing the network state and rerunning the trajectory can
also change these events.

This file models exact real arithmetic. It uses a common positive time
constant when comparing cells. Underflow or rounding in the runtime can
create additional ties.
-/

namespace NERVA.Dynamics.SpikeDecision

noncomputable section

abbrev Event := ℕ × Bool

def duration : List Event → ℕ
  | [] => 0
  | e :: es => e.1 + duration es

def advance (τ : ℝ) (x : ℝ) : List Event → ℝ
  | [] => x
  | e :: es => advance τ (decayFactor e.1 τ * x + if e.2 then 1 else 0) es

def silent (events : List Event) : Prop := ∀ e ∈ events, e.2 = false

variable {τ : ℝ}

/-- The exact residue of two starting traces under the same events. -/
theorem difference (hτ : 0 < τ) (es : List Event) (x y : ℝ) :
    advance τ x es - advance τ y es = decayFactor (duration es) τ * (x - y) := by
  induction es generalizing x y with
  | nil => simp [advance, duration]
  | cons e es ih =>
    rw [advance, advance, ih, duration, decayFactor_add _ _ hτ]
    ring

/-- Subtracting the old contribution recovers the sum of decayed new spikes. -/
theorem decompose (hτ : 0 < τ) (es : List Event) (x : ℝ) :
    advance τ x es = decayFactor (duration es) τ * x + advance τ 0 es := by
  have hd := difference hτ es x 0
  rw [sub_zero] at hd
  exact (sub_eq_iff_eq_add).mp hd

theorem nonnegative (hτ : 0 < τ) (es : List Event) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ advance τ x es := by
  induction es generalizing x with
  | nil => exact hx
  | cons e es ih =>
    rw [advance]
    apply ih
    refine add_nonneg (mul_nonneg (decayFactor_pos _ hτ).le hx) ?_
    split <;> norm_num

/-- Positive fresh evidence is equivalent to at least one new spike. -/
theorem no_contribution_iff (hτ : 0 < τ) (es : List Event) :
    advance τ 0 es = 0 ↔ silent es := by
  induction es with
  | nil => simp [advance, silent]
  | cons e es ih =>
    cases he : e.2 with
    | false => simp [advance, he, ih, silent]
    | true =>
      have hp : 0 < advance τ 1 es := by
        rw [decompose hτ, mul_one]
        exact add_pos_of_pos_of_nonneg (decayFactor_pos _ hτ)
          (nonnegative hτ _ le_rfl)
      simp [advance, he, hp.ne', silent]

def count : List Event → ℝ
  | [] => 0
  | e :: es => (if e.2 then 1 else 0) + count es

/-- Each new spike adds at least the factor for the entire window
and at most one unit to the observation. -/
theorem spike_bounds (hτ : 0 < τ) (es : List Event) :
    decayFactor (duration es) τ * count es ≤ advance τ 0 es ∧
    advance τ 0 es ≤ count es := by
  induction es with
  | nil => simp [count, advance]
  | cons e es ih =>
    let z : ℝ := if e.2 then 1 else 0
    have hz : 0 ≤ z := by unfold z; split <;> norm_num
    have ha := decayFactor_antitone hτ (Nat.le_add_left (duration es) e.1)
    have hcount : 0 ≤ count es := (nonnegative hτ _ le_rfl).trans ih.2
    rw [advance, count, duration, mul_zero, zero_add, decompose hτ es z, mul_add]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_right ha hz)
      ((mul_le_mul_of_nonneg_right ha hcount).trans ih.1),
      add_le_add (mul_le_of_le_one_left hz (decayFactor_le_one _ hτ)) ih.2⟩

variable {ι : Type*}

def wins (a : ι) (x : ι → ℝ) : Prop := ∀ b, b ≠ a → x b < x a

/-- A common silent interval of any finite duration preserves *every*
strict winner. A winner alone does not establish a response to this image. -/
theorem silent_wins_iff (hτ : 0 < τ) {d : ℕ} (events : ι → List Event)
    (ht : ∀ i, duration (events i) = d) (hs : ∀ i, silent (events i))
    (x : ι → ℝ) (a : ι) :
    wins a (fun i => advance τ (x i) (events i)) ↔ wins a x := by
  have step (i : ι) :
      advance τ (x i) (events i) = decayFactor d τ * x i := by
    rw [decompose hτ, ht, (no_contribution_iff hτ _).mpr (hs i), add_zero]
  simp only [wins, step, mul_lt_mul_iff_right₀ (decayFactor_pos d hτ)]

/-- If the previous winner must change, the new winner has to fire.
Different neurons can have different event partitions of the interval. -/
theorem change_requires_spike (hτ : 0 < τ) {d : ℕ} (events : ι → List Event)
    (ht : ∀ i, duration (events i) = d) (x : ι → ℝ) (a b : ι)
    (ne : b ≠ a) (old : x a ≤ x b)
    (new : wins a (fun i => advance τ (x i) (events i))) :
    ¬ silent (events a) := by
  intro hs
  have h := new b ne
  dsimp only at h
  rw [decompose hτ, decompose hτ (events a) (x a), ht, ht,
    (no_contribution_iff hτ _).mpr hs, add_zero] at h
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left old (decayFactor_pos d hτ).le).trans
    (le_add_of_nonneg_right (nonnegative hτ _ le_rfl)))) h

/-- A sufficient fresh margin against all rivals if no rival previously
led the desired cell by more than B. -/
theorem robust_winner (hτ : 0 < τ) {d : ℕ} (events : ι → List Event)
    (ht : ∀ i, duration (events i) = d) (x : ι → ℝ) (a : ι) (B : ℝ)
    (bound : ∀ b, b ≠ a → x b - x a ≤ B)
    (margin : ∀ b, b ≠ a → decayFactor d τ * B <
      advance τ 0 (events a) - advance τ 0 (events b)) :
    wins a (fun i => advance τ (x i) (events i)) := by
  intro b ne
  have h := (mul_le_mul_of_nonneg_left (bound b ne) (decayFactor_pos d hτ).le).trans_lt
    (margin b ne)
  dsimp only
  rw [decompose hτ (events b) (x b), decompose hτ (events a) (x a), ht, ht]
  linarith only [h]

end

end NERVA.Dynamics.SpikeDecision
