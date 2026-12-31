import Mathlib

/-!
Two possible signs, one fixed initial local state. The conditional mean
is computed from two possible outcomes, never two successive updates.
No distribution over histories or amplitudes is assumed.
-/
namespace Research.CenteredRecovery
noncomputable section

/-- Outcomes a and b have conditional probabilities p and 1-p. -/
def drift (w p a b : ℝ) : ℝ := p * (a - w) + (1 - p) * (b - w)

theorem balanced (w a b : ℝ) : drift w (1/2) a b = (a + b) / 2 - w := by
  unfold drift
  ring

/-- The compensating move can at most reach zero. -/
theorem upward_cost {w p a b r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (other : 0 ≤ b) (rise : r ≤ a - w) :
    p * r - (1 - p) * w ≤ drift w p a b := by
  unfold drift
  linarith [mul_le_mul_of_nonneg_left rise hp.1,
    mul_nonneg (sub_nonneg.mpr hp.2) other]

/-- Reflection at the upper boundary. -/
theorem downward_cost {W w p a b r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (other : b ≤ W) (fall : r ≤ w - a) :
    p * r - (1 - p) * (W - w) ≤ -drift w p a b := by
  unfold drift
  linarith [mul_le_mul_of_nonneg_left fall hp.1,
    mul_le_mul_of_nonneg_left other (sub_nonneg.mpr hp.2)]

theorem recovery_at_zero {a b r : ℝ} (other : 0 ≤ b) (rise : r ≤ a) :
    r / 2 ≤ drift 0 (1/2) a b := by
  rw [balanced]
  linarith

theorem recovery_at_cap {W a b r : ℝ} (other : b ≤ W) (fall : r ≤ W - a) :
    r / 2 ≤ -drift W (1/2) a b := by
  rw [balanced]
  linarith

/-- Bounded outcomes with positive probability on each branch. Even
without equal sign probabilities, zero drift forces both endpoints to stick. -/
theorem absorbing {W p a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : a ∈ Set.Icc 0 W) (hb : b ∈ Set.Icc 0 W) :
    (drift 0 p a b = 0 ↔ a = 0 ∧ b = 0) ∧
    (drift W p a b = 0 ↔ a = W ∧ b = W) := by
  have pq := sub_pos.mpr hp'
  constructor
  · constructor
    · intro h
      unfold drift at h
      have l := mul_nonneg hp.le ha.1
      have r := mul_nonneg pq.le hb.1
      exact ⟨(mul_eq_zero.mp (show p * a = 0 by linarith)).resolve_left hp.ne',
        (mul_eq_zero.mp (show (1-p) * b = 0 by linarith)).resolve_left pq.ne'⟩
    · rintro ⟨rfl,rfl⟩
      simp [drift]
  · constructor
    · intro h
      unfold drift at h
      have l := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr ha.2)
      have r := mul_nonpos_of_nonneg_of_nonpos pq.le (sub_nonpos.mpr hb.2)
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (show p * (a-W) = 0 by linarith)).resolve_left hp.ne'),
        sub_eq_zero.mp ((mul_eq_zero.mp (show (1-p) * (b-W) = 0 by linarith)).resolve_left pq.ne')⟩
    · rintro ⟨rfl,rfl⟩
      simp [drift]

/-- A drift tolerance ε at equal probabilities allows at most 2ε
additional motion beyond the distance to the nearer boundary. -/
theorem near_boundary {W w a b ε : ℝ} (ha : a ∈ Set.Icc 0 W) (hb : b ∈ Set.Icc 0 W)
    (tol : |drift w (1/2) a b| ≤ ε) :
    |a - w| ≤ min w (W - w) + 2 * ε ∧ |b - w| ≤ min w (W - w) + 2 * ε := by
  have e := (abs_nonneg _).trans tol
  rw [balanced] at tol
  obtain ⟨lo,hi⟩ := abs_le.mp tol
  obtain ⟨al,ah⟩ := ha
  obtain ⟨bl,bh⟩ := hb
  rcases le_total w (W - w) with h | h
  · rw [min_eq_left h]
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  · rw [min_eq_right h]
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- A local alternative. q is the usual unsigned evidence step and
b is the same extra allowance for both signs at this state. -/
def step (W w q b : ℝ) : ℝ := q * min w (W - w) + b
def up (W w q b : ℝ) : ℝ := w + min (step W w q b) (W - w)
def down (W w q b : ℝ) : ℝ := w - min (step W w q b) w

private theorem room {W w q : ℝ} (hw : w ∈ Set.Icc 0 W) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    q * min w (W - w) ∈ Set.Icc 0 (min w (W - w)) := by
  have m := le_min hw.1 (sub_nonneg.mpr hw.2)
  exact ⟨mul_nonneg hq.1 m, mul_le_of_le_one_left m hq.2⟩

theorem bounded {W w q b : ℝ} (hw : w ∈ Set.Icc 0 W)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) :
    up W w q b ∈ Set.Icc w W ∧ down W w q b ∈ Set.Icc 0 w := by
  have h : 0 ≤ step W w q b := add_nonneg (room hw hq).1 hb
  exact ⟨⟨le_add_of_nonneg_right (le_min h (sub_nonneg.mpr hw.2)),
    (le_sub_iff_add_le'.mp (min_le_right _ _))⟩,
    ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_self _ (le_min h hw.1)⟩⟩

theorem closed {W w q : ℝ} (hw : w ∈ Set.Icc 0 W) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    up W w q 0 = w + q * min w (W - w) ∧ down W w q 0 = w - q * min w (W - w) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (room hw hq).2
  simp [up, down, step, min_eq_left h₁, min_eq_left h₂]

theorem balanced_bound {W w q b : ℝ} (hw : w ∈ Set.Icc 0 W)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) :
    |drift w (1/2) (up W w q b) (down W w q b)| ≤ b / 2 := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (room hw hq).2
  have bonus : q * min w (W - w) ≤ step W w q b := le_add_of_nonneg_right hb
  have u := le_min bonus h₂
  have d := le_min bonus h₁
  have cu := min_le_left (step W w q b) (W - w)
  have cd := min_le_left (step W w q b) w
  rw [balanced, up, down]
  unfold step at *
  apply abs_le.mpr
  constructor <;> linarith

/-- For unequal probabilities, split the imbalance from the clipping bias. -/
theorem split (w p a b : ℝ) :
    drift w p a b = drift w (1/2) a b + (p - 1/2) * (a - b) := by
  unfold drift
  ring

theorem unequal_bound {W w q b : ℝ} (p : ℝ) (hw : w ∈ Set.Icc 0 W)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) :
    |drift w p (up W w q b) (down W w q b)| ≤
      b / 2 + |2 * p - 1| * step W w q b := by
  obtain ⟨hu,hd⟩ := bounded hw hq hb
  have diff : |up W w q b - down W w q b| ≤ 2 * step W w q b := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hd.2.trans hu.1))]
    unfold up down
    linarith [min_le_left (step W w q b) (W - w), min_le_left (step W w q b) w]
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add (balanced_bound hw hq hb) ?_)
  rw [abs_mul, show 2 * p - 1 = 2 * (p - 1/2) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left diff (abs_nonneg _)).trans_eq (by ring)

theorem sharp {W b : ℝ} (q : ℝ) (hb : b ∈ Set.Icc 0 W) :
    up W 0 q b = b ∧ down W 0 q b = 0 ∧ up W W q b = W ∧ down W W q b = W - b ∧
    drift 0 (1/2) (up W 0 q b) (down W 0 q b) = b / 2 ∧
    drift W (1/2) (up W W q b) (down W W q b) = -(b / 2) := by
  have cap := hb.1.trans hb.2
  rw [balanced, balanced]
  simp [up, down, step, min_eq_left hb.2, min_eq_right hb.1,
    min_eq_left cap, min_eq_right cap]
  ring

/-- A per-step allowance can be budgeted across arbitrary local histories.
This bounds a sum of conditional drifts, not the realized trajectory. -/
theorem accumulated {W : ℝ} (n : ℕ) {w q b : ℕ → ℝ}
    (hw : ∀ i < n, w i ∈ Set.Icc 0 W) (hq : ∀ i < n, q i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i < n, 0 ≤ b i) :
    |∑ i ∈ Finset.range n, drift (w i) (1/2)
        (up W (w i) (q i) (b i)) (down W (w i) (q i) (b i))| ≤
      (∑ i ∈ Finset.range n, b i) / 2 := by
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have lt := Finset.mem_range.mp hi
  exact balanced_bound (hw i lt) (hq i lt) (hb i lt)

/-! A distinct obstruction: a silent input representation at zero.
State order is magnitude, input mean and evidence. The target residual
is supplied; it may follow any trajectory. -/
abbrev State := ℝ × ℝ × ℝ

def observe (W sign α β gain x u : ℝ) (s : State) : State :=
  let e := (1 - α) * s.2.2 + α * (x - s.2.1) * u
  let target := if sign * e > 0 then W else 0
  (s.1 + gain * |e| * (target - s.1), s.2.1 + β * (x - s.2.1), e)

/-- All observed amplitudes are proportional to the current weight.
This excludes queued pulses emitted at an older, nonzero weight. -/
def amplitudeStep (W sign α β gain scale u : ℝ) (s : State) : State :=
  let amount := |s.1 * scale|
  observe W sign α β gain (amount / (1 + amount)) u s

theorem zero_step (W sign α β gain scale u : ℝ) :
    amplitudeStep W sign α β gain scale u (0,0,0) = (0,0,0) := by
  simp [amplitudeStep, observe]

def run (W sign α β : ℝ) (gain scale u : ℕ → ℝ) : ℕ → State
  | 0 => (0,0,0)
  | t + 1 => amplitudeStep W sign α β (gain t) (scale t) (u t) (run W sign α β gain scale u t)

theorem zero_run (W sign α β : ℝ) (gain scale u : ℕ → ℝ) (n : ℕ) :
    run W sign α β gain scale u n = (0,0,0) := by
  induction n with
  | zero => rfl
  | succ t ih => rw [run, ih, zero_step]

/-- If the initial mean is set to the observed value, even an
independent signal cannot create evidence on that first step. -/
theorem matched_first (W sign α β gain x u : ℝ) :
    observe W sign α β gain x u (0,x,0) = (0,x,0) := by
  simp [observe]

/-- A positive, weight-independent observation can instead open the
standard E update if the target residual aligns with the contact sign. -/
theorem independent_input {W sign α gain x u : ℝ} (β : ℝ)
    (cap : 0 < W) (learn : 0 < gain) (a : 0 < α) (input : 0 < x)
    (aligned : 0 < sign * u) :
    0 < (observe W sign α β gain x u (0,0,0)).1 := by
  have p : 0 < sign * (α * x * u) := by
    rw [show sign * (α * x * u) = (α * x) * (sign * u) by ring]
    exact mul_pos (mul_pos a input) aligned
  have e : α * x * u ≠ 0 := (mul_ne_zero_iff.mp p.ne').2
  simp only [observe, mul_zero, sub_zero, zero_add, ite_eq_left p]
  exact mul_pos (mul_pos learn (abs_pos.mpr e)) cap

end
end Research.CenteredRecovery
