module

public import Research.Temporal.Plasticity

@[expose] public section

/-! LR-0084. Pair windows and an optional linear consolidation rule.
The drive in the second part is a local fast trace. The equations
do not inspect decisions, ground truth or downstream utility. -/
namespace Research.LocalDynamics.Association
open Temporal.Plasticity

theorem nested {arrival event narrow wide : ℕ} (longer : narrow ≤ wide)
    (early : earlyPair arrival event narrow) : earlyPair arrival event wide :=
  ⟨early.1,lt_of_lt_of_le early.2 (Nat.add_le_add_left longer _)⟩

theorem extra_pairs {arrival event narrow wide : ℕ} :
    (earlyPair arrival event wide ∧ ¬earlyPair arrival event narrow) ↔
      arrival < event ∧ narrow ≤ event-arrival ∧ event-arrival < wide := by
  rw [pair_band,pair_band]
  omega

theorem no_timing_separation {signal distractor : ℕ} (positive : 0 < distractor)
    (nearer : distractor ≤ signal) :
    ¬∃ width, earlyPair 0 signal width ∧ ¬ earlyPair 0 distractor width := by
  simp only [earlyPair]
  omega

noncomputable section

def mix (p x u : ℝ) := p*x + (1-p)*u
def trace (p x u : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => mix p (trace p x u n) u

variable {p x u a b : ℝ}

theorem invariant (legal : p ∈ Set.Icc (0:ℝ) 1)
    (old : x ∈ Set.Icc a b) (fresh : u ∈ Set.Icc a b) :
    mix p x u ∈ Set.Icc a b := by
  unfold mix
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left old.1 legal.1,
      mul_le_mul_of_nonneg_left fresh.1 (sub_nonneg.mpr legal.2)]
  · nlinarith [mul_le_mul_of_nonneg_left old.2 legal.1,
      mul_le_mul_of_nonneg_left fresh.2 (sub_nonneg.mpr legal.2)]

theorem closed (p x u : ℝ) (n : ℕ) :
    trace p x u n = u + p^n * (x-u) := by
  induction n with
  | zero => simp [trace]
  | succ n ih => rw [trace,mix,ih,pow_succ]; ring

theorem retention (p : ℝ) (n : ℕ) : trace p 1 0 n = p^n := by simp [closed]
theorem acquisition (p : ℝ) (n : ℕ) : trace p 0 1 n = 1-p^n := by simp [closed,sub_eq_add_neg]

/-- Two separate traces with matched decay and opposed constant drives.
This is a constraint of that particular model, not a capacity law. -/
theorem joint_iff (p a b : ℝ) (n : ℕ) :
    (a ≤ trace p 1 0 n ∧ b ≤ trace p 0 1 n) ↔ p^n ∈ Set.Icc a (1-b) := by
  rw [retention,acquisition,Set.mem_Icc]
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,by linarith⟩

theorem incompatibility {a b : ℝ} (demand : 1 < a+b) (n : ℕ) :
    ¬∃ p, a ≤ trace p 1 0 n ∧ b ≤ trace p 0 1 n := by
  rintro ⟨p,h⟩
  obtain ⟨_,_⟩ := (joint_iff p a b n).mp h
  linarith

theorem different_clocks :
    (9/10:ℝ) ≤ trace 0.99 1 0 4 ∧ (9/10:ℝ) ≤ trace 0.5 0 1 4 := by
  rw [retention,acquisition]
  norm_num

theorem faster_forgets {slow fast : ℝ} (fastPos : 0 ≤ fast)
    (faster : fast < slow) {n : ℕ} (time : 0 < n) :
    trace fast 1 0 n < trace slow 1 0 n ∧ trace slow 0 1 n < trace fast 0 1 n := by
  simp only [retention,acquisition]
  have lt := pow_lt_pow_left₀ faster fastPos time.ne'
  exact ⟨lt,by linarith⟩

/-- A slow register fed only by a decaying fast trace may never
reach a fixed readout level. -/
theorem transient_ceiling {fast slow : ℝ} (fastRate : fast ∈ Set.Ico (0:ℝ) 1)
    (slowRate : slow ∈ Set.Icc (0:ℝ) 1) (z : ℕ → ℝ) (start : z 0 = 0)
    (step : ∀ n, z (n+1) = mix slow (z n) (fast^n)) (n : ℕ) :
    z n ≤ (1-slow) * (1-fast^n) / (1-fast) := by
  have pos := sub_pos.mpr fastRate.2
  have nonneg := sub_nonneg.mpr slowRate.2
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [step,mix]
    have mass : 0 ≤ (1-slow) * (1-fast^n) / (1-fast) :=
      div_nonneg (mul_nonneg nonneg (sub_nonneg.mpr
        (pow_le_one₀ fastRate.1 fastRate.2.le))) pos.le
    have le := (mul_le_mul_of_nonneg_left ih slowRate.1).trans
      (mul_le_of_le_one_left mass slowRate.2)
    apply (add_le_add_left le _).trans
    apply le_of_eq
    rw [pow_succ]
    field_simp
    ring

end
end Research.LocalDynamics.Association
