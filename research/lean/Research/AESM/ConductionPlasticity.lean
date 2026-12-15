module

public import Research.AESM.DynamicGeometry

@[expose] public section

/-! LR-0077. Delays in integer ticks. The local adjustment is a reduced
bounded controller, not an assertion about an implicit timing target. -/
namespace Research.AESM.ConductionPlasticity

open DynamicGeometry

def adjust (d target step : ℕ) : ℕ :=
  if d ≤ target then min target (d+step) else max target (d-step)

theorem delay_box {d target lo hi : ℕ} (step : ℕ)
    (before : d ∈ Set.Icc lo hi) (localTarget : target ∈ Set.Icc lo hi) :
    adjust d target step ∈ Set.Icc lo hi := by
  simp only [Set.mem_Icc] at *
  unfold adjust
  split <;> constructor <;> omega

theorem delay_step (d target step : ℕ) :
    adjust d target step ≤ d+step ∧ d ≤ adjust d target step + step := by
  unfold adjust
  split <;> constructor <;> omega

theorem gap_after (d target step : ℕ) :
    Nat.dist (adjust d target step) target = Nat.dist d target - step := by
  unfold Nat.dist adjust
  split <;> omega

theorem fixed_target (d : ℕ → ℕ) (target step : ℕ)
    (rule : ∀ i, d (i+1) = adjust (d i) target step) (n : ℕ) :
    Nat.dist (d n) target = Nat.dist (d 0) target - n*step := by
  induction n with
  | zero => simp
  | succ n ih => rw [rule, gap_after, ih, Nat.succ_mul, Nat.sub_sub]

structure Packet where
  id : ℕ
  target : ℕ
  arrival : ℕ
  amplitude : ℝ

/-- Attenuation, polarity and weight are evaluated at emission. -/
noncomputable def emit (flow : ℕ → Graph) (gain : Graph → ℕ → ℝ) (t e : ℕ) : Packet :=
  ⟨e, (flow t).dst e, t+(flow t).delay e, gain (flow t) e * (flow t).weight e⟩

theorem frozen_packet {x y : ℕ → Graph} (gain : Graph → ℕ → ℝ) (e : ℕ)
    {t : ℕ} (same : x t = y t) : emit x gain t e = emit y gain t e := by
  simp [emit,same]

theorem strictly_later (x : ℕ → Graph) (gain : Graph → ℕ → ℝ) {t e : ℕ}
    (ok : Valid (x t)) (live : e ∈ (x t).links) : t < (emit x gain t e).arrival :=
  Nat.lt_add_of_pos_right (ok e live).2.2

theorem overtaking {t u d d' : ℕ} (later : t ≤ u) :
    u+d' < t+d ↔ u-t+d' < d := by omega

theorem bounded_overtaking :
    1 ≤ adjust 4 1 3 ∧ 1 + adjust 4 1 3 < 0 + 4 := by decide

/-- Confirmed direction, using an arrival and its nearest post. The
filter for eligibility and resource availability is separate. -/
def suggestion (lo hi d step arrival post : ℕ) :=
  if arrival ≤ post then min hi (d + min step (post-arrival))
  else max lo (d - min step (arrival-post))

theorem observed_step {lo hi d : ℕ} (allowed : d ∈ Set.Icc lo hi)
    (step arrival post : ℕ) : suggestion lo hi d step arrival post ∈ Set.Icc lo hi ∧
    suggestion lo hi d step arrival post ≤ d + step ∧
    d ≤ suggestion lo hi d step arrival post + step := by
  simp only [Set.mem_Icc] at *
  unfold suggestion
  split <;> omega

/-- Only under this consistency condition does an observed difference
correspond to the residual error against a fixed target delay. -/
theorem target_equivalence {lo hi d target : ℕ} (step sent : ℕ)
    (fits : target ∈ Set.Icc lo hi) :
    suggestion lo hi d step (sent+d) (sent+target) = adjust d target step := by
  simp only [Set.mem_Icc] at *
  unfold suggestion adjust
  split_ifs <;> omega

end Research.AESM.ConductionPlasticity
