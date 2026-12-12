import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! H109. Ideal integrated hazard from the instant of a rate change,
after any old-rate arrivals. Rates are in Hz, durations in seconds.
The recurrent kernel receives per-channel counts after sensory integration,
never the rates, RGB values, exact event times or residual hazards.
No assumption about native rounding or the realised random draws. -/
namespace Research.TerminalVisibility

/-- Strictly short of the next event at every elapsed time in the interval. -/
def Quiet (h r duration : ℝ) :=
  ∀ s : ℝ, 0 ≤ s → s ≤ duration → r*s < h

/-- Valid until the first event, before any new waiting hazard is drawn. -/
def remaining (h r duration : ℝ) := h - r*duration

theorem quiet (h r t : ℝ) (rate : 0 ≤ r) (margin : r*t < h) : Quiet h r t := by
  intro s _ le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left le rate) margin

theorem both_quiet (h a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (margin : max a b * t < h) : Quiet h a t ∧ Quiet h b t := by
  exact ⟨quiet h a t ha (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left a b) ht) margin),
         quiet h b t hb (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right a b) ht) margin)⟩

theorem residual_gap (h a b t : ℝ) (positive : 0 < t) (lt : a < b) :
    remaining h b t < remaining h a t := by
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right lt positive) h

section Sensor
variable {C : Type}

/-- The same channel function in both arms fixes the preceding state and
random tape for that channel. A positive output bin must have had a first
input event by its end. No independence or event count law is needed. -/
def Causal (sample : C → ℝ → Nat → Nat) (h : C → ℝ) (dt : ℝ) :=
  ∀ c r i, sample c r i ≠ 0 →
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ ((i+1 : Nat) : ℝ)*dt ∧ r*s = h c

def bins (sample : C → ℝ → Nat → Nat) (rate : C → ℝ) (i : Nat) (c : C) :=
  sample c (rate c) i

/-- Only changed channels need a strict margin. Unchanged channels may
fire arbitrarily often, subject to the same channel response in both arms. -/
theorem equal_bins (sample : C → ℝ → Nat → Nat) (h a b : C → ℝ) (dt : ℝ) (n : Nat)
    (causal : Causal sample h dt) (hd : 0 ≤ dt)
    (safe : ∀ c, a c ≠ b c → 0 ≤ a c ∧ 0 ≤ b c ∧ max (a c) (b c) * (n*dt) < h c) :
    ∀ i < n, bins sample a i = bins sample b i := by
  intro i hi
  funext c
  unfold bins
  by_cases same : a c = b c
  · rw [same]
  obtain ⟨ha,hb,margin⟩ := safe c same
  have nonneg : 0 ≤ (n : ℝ)*dt := mul_nonneg (Nat.cast_nonneg _) hd
  obtain ⟨left,right⟩ := both_quiet _ _ _ _ ha hb nonneg margin
  have zero (r : ℝ) (silent : Quiet (h c) r (n*dt)) : sample c r i = 0 := by
    by_contra active
    obtain ⟨s,hs,limit,event⟩ := causal c r i active
    have upto : ((i+1 : Nat) : ℝ) ≤ n := by exact_mod_cast (show i+1 ≤ n from hi)
    exact (silent s hs (le_trans limit (mul_le_mul_of_nonneg_right upto hd))).ne event
  exact (zero _ left).trans (zero _ right).symm

end Sensor

section Kernel
variable {S B Echo Out : Type}

/-- Include every influence downstream of the sensory bins in S, including
the internal random state, synapses, clocks and any carried motor state. -/
def run (step : S → B → Echo → S × Out) (start : S) (input : Nat → B)
    (copy : Nat → Echo) : Nat → S × List Out
  | 0 => (start, [])
  | i+1 =>
    let prior := run step start input copy i
    let next := step prior.1 (input i) (copy i)
    (next.1, next.2 :: prior.2)

/-- The list holds every output in reverse order. Equal per-channel input
vectors and action copies imply equal states and full output histories. -/
theorem coupled (step : S → B → Echo → S × Out) (start : S)
    (x y : Nat → B) (left right : Nat → Echo) (n : Nat)
    (seen : ∀ i < n, x i = y i) (echo : ∀ i < n, left i = right i) :
    ∀ j ≤ n, run step start x left j = run step start y right j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run, run, ih (Nat.le_of_succ_le hj), seen j hj, echo j hj]

/-- Every architecture has its own state type, transition and readout.
The two stimuli are paired *within* each architecture. No equality
between different architectures is claimed. -/
theorem paired_scaling {A Key : Type} {State Result : A → Type}
    (model : (a : A) → State a → B → Echo → State a × Result a)
    (start : (a : A) → State a) (decode : (a : A) → State a × List (Result a) → Key)
    (x y : Nat → B) (left right : Nat → Echo)
    (seen : ∀ i < 32, x i = y i) (echo : ∀ i < 32, left i = right i) :
    ∀ a, decode a (run (model a) (start a) x left 32) =
      decode a (run (model a) (start a) y right 32) := by
  intro a
  exact congrArg (decode a) (coupled (model a) (start a) x y left right 32 seen echo 32 (Nat.le_refl _))

/-- Direct composition for a single 320 ms hold. Only channels whose
held rates differ must be known to stay below the next event. -/
theorem hidden_detail {C : Type} (sample : C → ℝ → Nat → Nat) (h a b : C → ℝ)
    (causal : Causal sample h (1/100))
    (safe : ∀ c, a c ≠ b c → 0 ≤ a c ∧ 0 ≤ b c ∧ max (a c) (b c) * (32*(1/100)) < h c)
    (step : S → (C → Nat) → Echo → S × Out) (start : S) (left right : Nat → Echo)
    (echo : ∀ i < 32, left i = right i) :
    ∀ j ≤ 32, run step start (bins sample a) left j = run step start (bins sample b) right j := by
  apply coupled _ _ _ _ _ _ _ _ echo
  apply equal_bins sample h a b _ 32 causal (by norm_num)
  simpa using safe

end Kernel

/-- Quiet for 32 ten-millisecond bins with rates 2 and 3. On the *same*
subsequent 8 Hz input, channel B reaches its next event after 5 ms,
strictly inside the next bin. Channel A is still below threshold. -/
theorem delayed_example :
    let t : ℝ := 32*(1/100 : ℝ)
    let a := remaining 1 2 t
    let b := remaining 1 3 t
    Quiet 1 2 t ∧ Quiet 1 3 t ∧ a = 9/25 ∧ b = 1/25 ∧
    Quiet a 8 (1/100) ∧ ∃ s : ℝ, 0 < s ∧ s < 1/100 ∧ 8*s = b := by
  refine ⟨quiet _ _ _ ?_ ?_, quiet _ _ _ ?_ ?_, ?_, ?_, quiet _ _ _ ?_ ?_,
          1/200, ?_, ?_, ?_⟩ <;> norm_num [remaining]

/-- Equality of the scalar number of spikes alone is insufficient. -/
example : ∃ x y : Bool → Nat, x false + x true = y false + y true ∧ x true ≠ y true := by
  exact ⟨fun c => if c then 1 else 0, fun c => if c then 0 else 1, rfl, by decide⟩

end Research.TerminalVisibility
