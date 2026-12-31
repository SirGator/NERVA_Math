import Research.Perception.SensoryAdaptation

/-!
Sample duration versus learning step. Exact real arithmetic for a fixed
record, with separate bounds for the application of a given evidence
sequence and a counterexample for sampling the evidence itself.
-/
namespace Research.CenteredResolution
open Research.Perception.SensoryAdaptation
noncomputable section

abbrev Signal := ℕ → ℝ

/-- Fraction of the original gap closed in n identical steps. -/
def effective (q : ℝ) (n : ℕ) : ℝ := 1 - (1 - q) ^ n

theorem held (q w target : ℝ) (n : ℕ) :
    trace q (fun _ => target) w n = update (effective q n) w target := by
  have h := constant_residual q w target n
  unfold Perception.SensoryAdaptation.residual at h
  unfold update effective
  linarith

/-- Exact composition for the exponentiated filter gain, provided the
signal being filtered is held fixed across the subdivisions. -/
theorem exponential (h τ : ℝ) (n : ℕ) :
    effective (1 - Real.exp (-h / τ)) n = 1 - Real.exp (-(n * h) / τ) := by
  rw [effective, sub_sub_cancel, ← Real.exp_nat_mul]
  congr 2
  ring

theorem next (q : ℝ) (n : ℕ) :
    effective q (n + 1) = effective q n + q * (1 - effective q n) := by
  unfold effective
  rw [pow_succ]
  ring

theorem unit {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    effective q n ∈ Set.Icc (0 : ℝ) 1 := by
  have h := sub_nonneg.mpr hq.2
  exact ⟨sub_nonneg.mpr (pow_le_one₀ h (sub_le_self _ hq.1)),
    sub_le_self _ (pow_nonneg h _)⟩

/-- Reusing the successively smaller gap makes the total effective
fraction smaller than the nominal sum by at most n(n-1)q²/2. -/
theorem nominal {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ n * q - effective q n ∧
    n * q - effective q n ≤ (n : ℝ) * (n - 1 : ℝ) / 2 * q ^ 2 := by
  induction n with
  | zero => simp [effective]
  | succ n ih =>
    rw [next]
    push_cast
    constructor
    · linarith [ih.1, mul_nonneg hq.1 (unit hq n).1]
    · linarith [ih.2, mul_nonneg hq.1 ih.1]

theorem strict {q : ℝ} (h : 0 < q) (h' : q ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    effective q n < n * q := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold effective
    push_cast
    nlinarith
  | succ n _ ih =>
    rw [next]
    push_cast
    linarith [mul_nonneg h.le (unit ⟨h.le, h'⟩ n).1]

/-- Fixed r = gate × absolute evidence. η is divided by ten. -/
theorem ten {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 0.01 * r - effective (0.001 * r) 10 ∧
    0.01 * r - effective (0.001 * r) 10 ≤ 0.000045 * r ^ 2 := by
  have hp : 0.001 * r ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hr.1, hr.2]
  have h := nominal hp 10
  norm_num only [Nat.cast_ofNat] at h
  constructor <;> linarith [h.1, h.2]

theorem ten_full :
    (0.00995511979025 : ℝ) < effective 0.001 10 ∧
    effective 0.001 10 < 0.00995511979026 := by
  norm_num [effective]

/-- Compare sequential updates to evaluating every proposal at the
initial weight. The supplied rates and targets are identical in both. -/
def run (q target : Signal) (w : ℝ) : Signal
  | 0 => w
  | t + 1 => update (q t) (run q target w t) (target t)

def proposals (q target : Signal) (w : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, q i * (target i - w)

theorem movement {W w ε : ℝ} {q target : Signal}
    (hw : w ∈ Set.Icc 0 W) (he : ε ≤ 1)
    (hq : ∀ i, q i ∈ Set.Icc 0 ε) (ht : ∀ i, target i ∈ Set.Icc 0 W) (n : ℕ) :
    run q target w n ∈ Set.Icc 0 W ∧ |run q target w n - w| ≤ n * ε * W := by
  induction n with
  | zero => simp [run, hw]
  | succ n ih =>
    have bound : |target n - run q target w n| ≤ W := by
      exact abs_le.mpr ⟨by linarith [(ht n).1, ih.1.2], by linarith [(ht n).2, ih.1.1]⟩
    rw [run]
    refine ⟨update_interval ⟨(hq n).1, (hq n).2.trans he⟩ ih.1 (ht n), ?_⟩
    rw [update, add_sub_right_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (hq n).1]
    have p := mul_le_mul (hq n).2 bound (abs_nonneg _) ((hq n).1.trans (hq n).2)
    push_cast
    linarith [ih.2]

theorem sequential_error {W w ε : ℝ} {q target : Signal}
    (hw : w ∈ Set.Icc 0 W) (he : ε ≤ 1)
    (hq : ∀ i, q i ∈ Set.Icc 0 ε) (ht : ∀ i, target i ∈ Set.Icc 0 W) (n : ℕ) :
    |run q target w n - w - proposals q target w n| ≤
      (n : ℝ) * (n - 1 : ℝ) / 2 * ε ^ 2 * W := by
  induction n with
  | zero => simp [run, proposals]
  | succ n ih =>
    have identity : run q target w (n+1) - w - proposals q target w (n+1) =
        (run q target w n - w - proposals q target w n) - q n * (run q target w n - w) := by
      rw [run, update, proposals, Finset.sum_range_succ, proposals]
      ring
    rw [identity]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (hq n).1]
    have p := mul_le_mul (hq n).2 (movement hw he hq ht n).2
      (abs_nonneg _) ((hq n).1.trans (hq n).2)
    push_cast
    linarith

/-- Remove the observable difference of proposals evaluated at w. The
remaining error only measures re-use of the updated weight in this block. -/
theorem one_block {W w : ℝ} {q target : Signal} (Q T : ℝ)
    (hw : w ∈ Set.Icc 0 W) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 0.001)
    (ht : ∀ i, target i ∈ Set.Icc 0 W) :
    |(run q target w 10 - update Q w T) - (proposals q target w 10 - Q * (T - w))|
      ≤ 0.000045 * W := by
  have h := sequential_error hw (by norm_num : (0.001:ℝ) ≤ 1) hq ht 10
  rw [update, show run q target w 10 - (w + Q * (T - w)) -
      (proposals q target w 10 - Q * (T - w)) =
      run q target w 10 - w - proposals q target w 10 by ring]
  norm_num only [Nat.cast_ofNat] at h
  linarith

/-! A supplied Ecount observation sequence, not a network trajectory.
State order is input mean, voltage mean, then eligibility. -/
abbrev State := ℝ × ℝ × ℝ

def observe (α β x u : ℝ) (s : State) : State :=
  (update β s.1 x, update β s.2.1 u,
    update α s.2.2 ((x - s.1) * (u - s.2.1)))

def start : State := (0, 1/2, 0)

def idle (α β : ℝ) : ℕ → State
  | 0 => start
  | k + 1 => observe α β 0 (1/2) (idle α β k)

theorem resting (α β : ℝ) (k : ℕ) : idle α β k = start := by
  induction k with
  | zero => rfl
  | succ k ih => rw [idle, ih]; simp [observe, start, update]

/-- At the coarse endpoint, any input has zero residual product because
the voltage equals its old mean. This covers count and average inputs. -/
theorem coarse (α β x : ℝ) : (observe α β x (1/2) start).2.2 = 0 := by
  simp [observe, update, start]

/-- Same single arrival in bin 8, same voltage mean and last voltage.
Only the order of the voltage excursions in bins 8 and 9 changes. -/
def lastThree (α β σ : ℝ) : ℝ × ℝ × ℝ :=
  let a := observe α β (1/2) (1/2 + σ/4) (idle α β 7)
  let b := observe α β 0 (1/2 - σ/4) a
  let c := observe α β 0 (1/2) b
  (a.2.2, b.2.2, c.2.2)

def eighth (α : ℝ) := α / 8
def ninth (α β : ℝ) := (1 - α) * eighth α + α * β * (1 + β) / 8
def tenth (α β : ℝ) := (1 - α) * ninth α β - α * β ^ 3 * (1 - β) / 8

theorem same_mean (σ : ℝ) :
    (7 * (1/2) + (1/2 + σ/4) + (1/2 - σ/4) + 1/2) / 10 = 1/2 := by ring

theorem fine (α β σ : ℝ) :
    lastThree α β σ = (σ * eighth α, σ * ninth α β, σ * tenth α β) := by
  simp only [lastThree, resting, observe, start, update, eighth, ninth, tenth]
  ext <;> ring

/-- A sufficient regime for all three evidences to lie strictly between zero and one. -/
theorem positive {α β : ℝ} (a : α ∈ Set.Ioc (0 : ℝ) (1/2))
    (b : β ∈ Set.Icc (0 : ℝ) (1/4)) :
    eighth α ∈ Set.Ioo (0 : ℝ) 1 ∧ ninth α β ∈ Set.Ioo (0 : ℝ) 1 ∧
    tenth α β ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  have hβ : β * (1 + β) ≤ 1 := by nlinarith
  have h8 : eighth α ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold eighth
    constructor <;> linarith
  have h9l : α / 16 ≤ ninth α β := by
    unfold ninth eighth
    have := mul_nonneg (mul_nonneg a0.le b0) (by linarith : 0 ≤ 1 + β)
    nlinarith
  have h9h : ninth α β < 1 := by
    unfold ninth eighth
    nlinarith [mul_le_mul_of_nonneg_left hβ a0.le]
  have h9p : 0 < ninth α β := by linarith
  have small : β ^ 3 * (1 - β) ≤ 1/8 := by
    calc
      _ ≤ (1/4 : ℝ) ^ 3 * 1 := by gcongr <;> linarith
      _ ≤ _ := by norm_num
  refine ⟨h8, ⟨h9p,h9h⟩, ?_, ?_⟩
  · unfold tenth
    have lo := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1 - α by linarith) h9p.le
    linarith [mul_le_mul_of_nonneg_left small a0.le]
  · unfold tenth
    have rem := mul_nonneg (mul_nonneg a0.le (pow_nonneg b0 3)) (by linarith : 0 ≤ 1 - β)
    linarith [mul_pos a0 h9p]

theorem clock :
    1 - Real.exp (-5 / 200) ∈ Set.Ioc (0 : ℝ) (1/2) ∧
    1 - Real.exp (-5 / 2000) ∈ Set.Icc (0 : ℝ) (1/4) := by
  refine ⟨⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)), ?_⟩,
    ⟨(sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))).le, ?_⟩⟩
  · linarith [Real.add_one_le_exp (-5 / 200)]
  · linarith [Real.add_one_le_exp (-5 / 2000)]

/-- Positive polarity, unit gate. Input e is the newly updated trace. -/
def publish (W η w e : ℝ) : ℝ := update (η * |e|) w (if 0 < e then W else 0)

def applyThree (W η w : ℝ) (es : ℝ × ℝ × ℝ) : ℝ :=
  publish W η (publish W η (publish W η w es.1) es.2.1) es.2.2

private theorem up {W η w e : ℝ} (h : w < W)
    (rate : η ∈ Set.Ioc (0 : ℝ) 1) (p : e ∈ Set.Ioo (0 : ℝ) 1) :
    publish W η w e ∈ Set.Ioo w W := by
  have q := mul_pos rate.1 p.1
  have small := (mul_le_of_le_one_left p.1.le rate.2).trans_lt p.2
  rw [publish, abs_of_pos p.1, ite_eq_left p.1, update]
  exact ⟨lt_add_of_pos_right _ (mul_pos q (sub_pos.mpr h)),
    by linarith [mul_lt_mul_of_pos_right small (sub_pos.mpr h)]⟩

private theorem down {η w e : ℝ} (W : ℝ) (h : 0 < w)
    (rate : η ∈ Set.Ioc (0 : ℝ) 1) (p : e ∈ Set.Ioo (0 : ℝ) 1) :
    publish W η w (-e) ∈ Set.Ioo 0 w := by
  have q := mul_pos rate.1 p.1
  have small := (mul_le_of_le_one_left p.1.le rate.2).trans_lt p.2
  rw [publish, abs_neg, abs_of_pos p.1, ite_eq_right (not_lt.mpr (neg_nonpos.mpr p.1.le)), update]
  exact ⟨by linarith [mul_lt_mul_of_pos_right small h],
    add_lt_of_neg_right _ (mul_neg_of_pos_of_neg q (sub_neg.mpr h))⟩

/-- Given the two normalized records and an interior starting weight,
5 ms resolves opposite updates and 50 ms has no update. -/
theorem opposite {W w : ℝ} (hw : w ∈ Set.Ioo 0 W) :
    let α := 1 - Real.exp (-5 / 200)
    let β := 1 - Real.exp (-5 / 2000)
    let α' := 1 - Real.exp (-50 / 200)
    let β' := 1 - Real.exp (-50 / 2000)
    publish W 0.01 w (observe α' β' (1/2) (1/2) start).2.2 = w ∧
    applyThree W 0.001 w (lastThree α β (-1)) < w ∧
    w < applyThree W 0.001 w (lastThree α β 1) := by
  dsimp only
  rw [coarse, fine, fine]
  simp only [one_mul, neg_one_mul, applyThree]
  have rate : (0.001:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨h8,h9,h10⟩ := positive clock.1 clock.2
  have l := down W hw.1 rate h8
  have m := down W l.1 rate h9
  have h := up hw.2 rate h8
  have j := up h.2 rate h9
  exact ⟨by simp [publish, update], ((down W m.1 rate h10).2.trans m.2).trans l.2,
    (h.1.trans j.1).trans (up j.2 rate h10).1⟩

/-- Mirrored evidence trajectories and complementary initial weights
remain complementary after all three nonzero observations. -/
theorem mirror (α β W η w : ℝ) :
    applyThree W η w (lastThree α β 1) +
      applyThree W η (W - w) (lastThree α β (-1)) = W := by
  have pair (v e : ℝ) : publish W η (W - v) (-e) = W - publish W η v e := by
    rcases lt_trichotomy e 0 with h | h | h
    · simp [publish, update, h, h.not_gt]
      ring
    · simp [publish, update, h]
    · simp [publish, update, h, h.not_gt]
      ring
  rw [fine, fine]
  simp only [one_mul, neg_one_mul, applyThree, pair]
  ring

/-- Group first or normalize first. These differ even for a fixed arrival tape. -/
def normalize (x : ℝ) : ℝ := x / (1 + x)

theorem count_window {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    normalize (∑ i, x i) ≤ (∑ i, normalize (x i)) ∧
    (∑ i, normalize (x i)) ≤ n * normalize (∑ i, x i) := by
  have pos : 0 < 1 + ∑ i, x i :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hx i)
  have part (i : Fin n) : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i)
  constructor
  · rw [normalize, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have p : 0 < 1 + x i := by linarith [hx i]
    exact div_le_div_of_nonneg_left (hx i) p (add_le_add_right (part i) _)
  · calc
      _ ≤ ∑ _ : Fin n, normalize (∑ i, x i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have p : 0 < 1 + x i := by linarith [hx i]
        unfold normalize
        rw [div_le_div_iff₀ p pos]
        linarith [part i]
      _ = _ := by simp

end
end Research.CenteredResolution
