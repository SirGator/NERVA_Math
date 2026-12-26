import Mathlib

namespace NERVA.Token

/-- A realized write contribution enters after decay and before clipping. -/
noncomputable def synapticTraceWrite (r s u : ℝ) : ℝ :=
  max (-(9 / 10)) (min (9 / 10) (r * s + u))

/-- Real-arithmetic form of one bounded transient edge update. -/
noncomputable def synapticTraceStep (retention trace write pre post polarity : ℝ) : ℝ :=
  synapticTraceWrite retention trace (write * (9 / 40 * polarity * pre * post))

theorem synapticTraceStep_bounds (r s g pre post p : ℝ) :
    synapticTraceStep r s g pre post p ∈ Set.Icc (-(9 / 10)) (9 / 10) := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem synapticTraceStep_closed (r s pre post p : ℝ)
    (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc (-(9 / 10)) (9 / 10)) :
    synapticTraceStep r s 0 pre post p = r * s := by
  obtain ⟨hr₀, hr₁⟩ := hr
  obtain ⟨hs₀, hs₁⟩ := hs
  have hlo := mul_le_mul_of_nonneg_left hs₀ hr₀
  have hhi := mul_le_mul_of_nonneg_left hs₁ hr₀
  unfold synapticTraceStep synapticTraceWrite
  rw [zero_mul, add_zero, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem synapticTrace_gain_bounds (s : ℝ) (hs : s ∈ Set.Icc (-(9 / 10)) (9 / 10)) :
    1 + s ∈ Set.Icc (1 / 10) (19 / 10) := by
  obtain ⟨lo, hi⟩ := hs
  constructor <;> linarith

/-- H70-C fixed gate. Evidence is the signed product of the preceding
presynaptic activity and the current postsynaptic activity. -/
noncomputable def intrinsicWrite (evidence trace : ℝ) : ℝ :=
  max 0 (min 1 ((|evidence| - 1 / 20) / (19 / 20))) *
    min |evidence - trace / (9 / 10)| 1

theorem intrinsicWrite_bounds (e s : ℝ) : intrinsicWrite e s ∈ Set.Icc 0 1 := by
  have hm : 0 ≤ min |e - s / (9 / 10)| 1 := le_min (abs_nonneg _) zero_le_one
  unfold intrinsicWrite
  constructor
  · exact mul_nonneg (le_max_left _ _) hm
  · calc
      _ ≤ 1 * min |e - s / (9 / 10)| 1 :=
        mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _)) hm
      _ ≤ 1 := by rw [one_mul]; exact min_le_right _ _

theorem intrinsicWrite_weak (e s : ℝ) (he : |e| ≤ 1 / 20) :
    intrinsicWrite e s = 0 := by
  have h : (|e| - 1 / 20) / (19 / 20) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by norm_num)
  unfold intrinsicWrite
  rw [max_eq_left ((min_le_right _ _).trans h), zero_mul]

theorem synapticTraceStep_intrinsic_weak (r s pre post p : ℝ)
    (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc (-(9 / 10)) (9 / 10))
    (he : |p * pre * post| ≤ 1 / 20) :
    synapticTraceStep r s (intrinsicWrite (p * pre * post) s) pre post p = r * s := by
  rw [intrinsicWrite_weak _ _ he, synapticTraceStep_closed _ _ _ _ _ hr hs]

/-- In the closed control all activities and polarities have the same effect
by `synapticTraceStep_closed`, so zero placeholders suffice. -/
noncomputable def closedTraceStep (r s : ℝ) : ℝ := synapticTraceStep r s 0 0 0 0

theorem synapticTrace_closed_difference (r s t : ℝ) (d : ℕ)
    (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc (-(9 / 10)) (9 / 10))
    (ht : t ∈ Set.Icc (-(9 / 10)) (9 / 10)) :
    (closedTraceStep r)^[d] s - (closedTraceStep r)^[d] t = r ^ d * (s - t) := by
  induction d generalizing s t with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (closedTraceStep r s) (closedTraceStep r t)
        (synapticTraceStep_bounds ..) (synapticTraceStep_bounds ..)]
    unfold closedTraceStep
    rw [synapticTraceStep_closed _ _ _ _ _ hr hs, synapticTraceStep_closed _ _ _ _ _ hr ht,
      ← mul_sub, pow_succ, mul_assoc]

/-- H70-D logistic write strength for `synapticTraceStep`, with the same
feature order as `SynapticWriteGate`. Strict bounds refer to real arithmetic. -/
noncomputable def synapticWriteGate (c₀ c₁ c₂ c₃ e s : ℝ) : ℝ :=
  let z := s / (1 / 1000 + |s|)
  Real.sigmoid (c₀ + c₁ * |e| + c₂ * |z| + c₃ * e * z)

theorem synapticWriteGate_bounds (c₀ c₁ c₂ c₃ e s : ℝ) :
    synapticWriteGate c₀ c₁ c₂ c₃ e s ∈ Set.Ioo 0 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- At fixed trace and absolute evidence, a positive agreement coefficient
favours reinforcement over reversal before the trace update is clipped. -/
theorem synapticWriteGate_agreement (c₀ c₁ c₂ c₃ e s : ℝ)
    (hc : 0 < c₃) (hes : 0 < e * s) :
    synapticWriteGate c₀ c₁ c₂ c₃ (-e) s < synapticWriteGate c₀ c₁ c₂ c₃ e s := by
  have h : 0 < c₃ * e * (s / (1 / 1000 + |s|)) := by
    rw [← mul_div_assoc, mul_assoc]
    exact div_pos (mul_pos hc hes) (by positivity)
  simp only [synapticWriteGate, abs_neg, Real.sigmoid_lt_iff, mul_neg, neg_mul]
  linarith

theorem synapticWriteGate_zero_agreement (c₀ c₁ c₂ e s : ℝ) :
    synapticWriteGate c₀ c₁ c₂ 0 (-e) s = synapticWriteGate c₀ c₁ c₂ 0 e s := by
  simp [synapticWriteGate]

/-- For the H70-F fit, even conflicting evidence cannot lower the gate
below its value at zero evidence. This bounds the gate, not the write delta. -/
theorem synapticWriteGate_h70f_lower (e s : ℝ) :
    Real.sigmoid (-1 / 2 + 9 * |s / (1 / 1000 + |s|)|) ≤
      synapticWriteGate (-1 / 2) 12 9 8 e s := by
  let z := s / (1 / 1000 + |s|)
  have hz : |z| ≤ 1 := by
    rw [abs_div, abs_of_pos (show 0 < 1 / 1000 + |s| by positivity),
      div_le_iff₀ (by positivity)]
    linarith
  have h : |e * z| ≤ |e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg e) hz
  apply Real.sigmoid_monotone
  linarith [neg_le_abs (e * z), abs_nonneg e]

theorem synapticWriteGate_h70f_threshold (e s : ℝ) (hs : 1 / 1000 ≤ |s|) :
    Real.sigmoid 4 ≤ synapticWriteGate (-1 / 2) 12 9 8 e s := by
  refine le_trans (Real.sigmoid_monotone ?_) (synapticWriteGate_h70f_lower e s)
  have hz : 1 / 2 ≤ |s / (1 / 1000 + |s|)| := by
    rw [abs_div, abs_of_pos (show 0 < 1 / 1000 + |s| by positivity),
      le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- H70-G read strength from the pre-step activities x and y, channel
polarity p, and stored trace s. Reading leaves the trace unchanged. -/
noncomputable def synapticReadGate (c₀ c₁ c₂ c₃ c₄ x y p s : ℝ) : ℝ :=
  let t := s / (9 / 10)
  Real.sigmoid (c₀ + c₁ * |x| + c₂ * |y| + c₃ * |t| + c₄ * p * x * y * t)

noncomputable def synapticReadGain (c₀ c₁ c₂ c₃ c₄ x y p s : ℝ) : ℝ :=
  1 + synapticReadGate c₀ c₁ c₂ c₃ c₄ x y p s * s

theorem synapticReadGate_bounds (c₀ c₁ c₂ c₃ c₄ x y p s : ℝ) :
    synapticReadGate c₀ c₁ c₂ c₃ c₄ x y p s ∈ Set.Ioo 0 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

theorem synapticReadGain_bounds (c₀ c₁ c₂ c₃ c₄ x y p s : ℝ)
    (hs : s ∈ Set.Icc (-(9 / 10)) (9 / 10)) :
    synapticReadGain c₀ c₁ c₂ c₃ c₄ x y p s ∈ Set.Ioo (1 / 10) (19 / 10) := by
  obtain ⟨hr, hr'⟩ := synapticReadGate_bounds c₀ c₁ c₂ c₃ c₄ x y p s
  have h : |synapticReadGate c₀ c₁ c₂ c₃ c₄ x y p s * s| < 9 / 10 := by
    rw [abs_mul, abs_of_pos hr]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hr.le)
      (mul_lt_of_lt_one_left (by norm_num) hr')
  obtain ⟨lo, hi⟩ := abs_lt.mp h
  unfold synapticReadGain
  constructor <;> linarith

/-- A magnitude-only gate is equivalent to scaling each trace once for the
query, independently of activity and polarity, while the stored trace is fixed. -/
theorem synapticReadGain_static (c₀ c₃ x y p s : ℝ) :
    synapticReadGain c₀ 0 0 c₃ 0 x y p s =
      1 + Real.sigmoid (c₀ + c₃ * |s / (9 / 10)|) * s := by
  simp [synapticReadGain, synapticReadGate]

/-- On a nonzero trace, only the activity-dependent score determines
whether two reads of the same edge have different gains. -/
theorem synapticReadGain_eq_iff (c₀ c₁ c₂ c₃ c₄ x y x' y' p s : ℝ) (hs : s ≠ 0) :
    let score := fun a b : ℝ => c₁ * |a| + c₂ * |b| + c₄ * p * a * b * (s / (9 / 10))
    synapticReadGain c₀ c₁ c₂ c₃ c₄ x y p s = synapticReadGain c₀ c₁ c₂ c₃ c₄ x' y' p s ↔
      score x y = score x' y' := by
  simp only [synapticReadGain, synapticReadGate, add_right_inj, mul_left_inj' hs,
    Real.sigmoid_injective.eq_iff]
  constructor <;> intro h <;> linarith

/-- The fitted H70-G read gate falls below half strength exactly when
the source activity magnitude exceeds this target-dependent threshold. -/
theorem synapticReadGate_h70g_below_half_iff (x y p s : ℝ) :
    synapticReadGate 6 (-12) 16 0 0 x y p s < 1 / 2 ↔ |x| > 1 / 2 + 4 / 3 * |y| := by
  conv_lhs => rw [one_div, ← Real.sigmoid_zero]
  simp only [synapticReadGate, zero_mul, add_zero, Real.sigmoid_lt_iff]
  constructor <;> intro h <;> linarith

theorem synapticReadGate_h70g_target_bound (x y p s : ℝ) (hx : |x| ≤ 1)
    (h : synapticReadGate 6 (-12) 16 0 0 x y p s < 1 / 2) : |y| < 3 / 8 := by
  rw [synapticReadGate_h70g_below_half_iff] at h
  linarith

/-- H70-H uses (8, 4) for the activity coefficients and (0, 0) in the
static control. Both gains stay close to fully open reading on every edge. -/
theorem synapticReadGain_h70h (c₁ c₂ x y p s : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    Real.sigmoid 6 ≤ synapticReadGate 6 c₁ c₂ 6 0 x y p s ∧
    |synapticReadGain 6 c₁ c₂ 6 0 x y p s - (1 + s)| ≤ (9 / 10) / (6 * Real.exp 7) := by
  let u := 6 * |s / (9 / 10)|
  let r := synapticReadGate 6 c₁ c₂ 6 0 x y p s
  have hr : Real.sigmoid (6 + u) ≤ r := by
    apply Real.sigmoid_monotone
    simp only [u, zero_mul, add_zero]
    linarith [mul_nonneg h₁ (abs_nonneg x), mul_nonneg h₂ (abs_nonneg y)]
  refine ⟨le_trans (Real.sigmoid_monotone (le_add_of_nonneg_right (by positivity))) hr, ?_⟩
  have hu : 6 * |s| ≤ 9 / 10 * Real.exp (u - 1) := by
    have he := Real.add_one_le_exp (u - 1)
    simp only [u, abs_div, abs_of_pos (show (0 : ℝ) < 9 / 10 by norm_num)] at he ⊢
    linarith
  have h := mul_le_mul_of_nonneg_right hu (Real.exp_pos 7).le
  rw [mul_assoc (9 / 10), ← Real.exp_add, show u - 1 + 7 = 6 + u by ring] at h
  calc
    _ = (1 - r) * |s| := by
      change |1 + r * s - (1 + s)| = _
      rw [abs_sub_comm, show 1 + s - (1 + r * s) = (1 - r) * s by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (show r ≤ 1 from Real.sigmoid_le_one _))]
    _ ≤ (1 - Real.sigmoid (6 + u)) * |s| := by gcongr
    _ ≤ _ := by
      rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, inv_mul_eq_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith

/-! H70-I. Local modulation before recurrent aggregation, in real arithmetic. -/
namespace LocalModulation

abbrev Level := Set.Icc (0 : ℝ) 1

structure Input where
  x : Level
  y : Level
  q : Level
  b : Level

structure State where
  h : ℝ
  a : ℝ
  m : ℝ

def State.valid (v : State) : Prop :=
  v.h ∈ Level ∧ v.a ∈ Level ∧ v.m ∈ Set.Icc (-1) 1

noncomputable def step (v : State) (i : Input) : State :=
  ⟨(v.h + i.b) / 2, v.a / 2 + i.x * (1 + (i.y : ℝ)) / 4,
    3 * v.m / 4 + ((i.q : ℝ) - i.y) / 4⟩

theorem step_valid (v : State) (i : Input) (hv : v.valid) : (step v i).valid := by
  obtain ⟨⟨hl, hu⟩, ⟨al, au⟩, ⟨ml, mu⟩⟩ := hv
  obtain ⟨xl, xu⟩ := i.x.property
  obtain ⟨yl, yu⟩ := i.y.property
  obtain ⟨ql, qu⟩ := i.q.property
  obtain ⟨bl, bu⟩ := i.b.property
  have hlo := mul_nonneg xl (add_nonneg zero_le_one yl)
  have hhi := mul_le_mul xu (add_le_add_right yu 1) (add_nonneg zero_le_one yl) zero_le_one
  simp only [State.valid, step, Level, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem from_zero_valid (history : List Input) :
    (history.foldl step ⟨0, 0, 0⟩).valid := by
  induction history using List.reverseRecOn with
  | nil => norm_num [State.valid, Level]
  | append_singleton xs i ih => simpa using step_valid _ i ih

/-- This comparison fixes all input magnitudes and averages at every step. -/
theorem history_difference (history : List Input) (v w : State) :
    let a := history.foldl step v
    let b := history.foldl step w
    a.h - b.h = (1 / 2 : ℝ) ^ history.length * (v.h - w.h) ∧
    a.a - b.a = (1 / 2 : ℝ) ^ history.length * (v.a - w.a) ∧
    a.m - b.m = (3 / 4 : ℝ) ^ history.length * (v.m - w.m) := by
  induction history generalizing v w with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨dh, da, dm⟩ := ih (step v i) (step w i)
    simp only [List.foldl_cons, dh, da, dm, List.length_cons, pow_succ]
    simp only [step]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The updated state scales the entire transmission, including its trace. -/
noncomputable def gain (v : State) (C D E : Level) : ℝ :=
  (1 + D * v.a) * (1 - C * v.h) * (1 + E * v.m)

theorem gain_bounds (v : State) (hv : v.valid) (C D E : Level) :
    gain v C D E ∈ Set.Icc 0 4 := by
  obtain ⟨⟨hl, hu⟩, ⟨al, au⟩, ⟨ml, mu⟩⟩ := hv
  obtain ⟨cl, cu⟩ := C.property
  obtain ⟨dl, du⟩ := D.property
  obtain ⟨el, eu⟩ := E.property
  have ha : 1 + D * v.a ∈ Set.Icc (0 : ℝ) 2 := by constructor <;> nlinarith
  have hh : 1 - C * v.h ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> nlinarith
  have hm : 1 + E * v.m ∈ Set.Icc (0 : ℝ) 2 := by constructor <;> nlinarith
  have hp := mul_nonneg ha.1 hh.1
  refine ⟨mul_nonneg hp hm.1, ?_⟩
  have upper := mul_le_mul ha.2 hh.2 hh.1 (by norm_num)
  simpa only [gain, mul_one, show (2 : ℝ) * 2 = 4 by norm_num] using
    mul_le_mul upper hm.2 hm.1 (by norm_num)

theorem transmission_bounds (v : State) (hv : v.valid) (C D E : Level)
    (s : ℝ) (hs : s ∈ Set.Icc (-(9 / 10)) (9 / 10)) :
    gain v C D E * (1 + s) ∈ Set.Icc 0 (38 / 5) := by
  obtain ⟨hl, hu⟩ := gain_bounds v hv C D E
  obtain ⟨sl, su⟩ := synapticTrace_gain_bounds s hs
  have h : 0 ≤ 1 + s := by linarith
  exact ⟨mul_nonneg hl h, (mul_le_mul hu su h (by norm_num)).trans (by norm_num)⟩

/-- Applied to the recurrent sum before adding the external drive. -/
noncomputable def threshold (u : ℝ) (F q : Level) : ℝ :=
  Real.sign u * max 0 (|u| - (F : ℝ) * q)

theorem threshold_abs_le (u : ℝ) (F q : Level) : |threshold u F q| ≤ |u| := by
  have h := mul_nonneg F.property.1 q.property.1
  have hs : |Real.sign u| ≤ 1 := by
    rcases Real.sign_apply_eq u with h | h | h <;> simp [h]
  rw [threshold, abs_mul, abs_of_nonneg (le_max_left 0 (|u| - (F : ℝ) * q))]
  exact (mul_le_of_le_one_left (le_max_left _ _) hs).trans
    (max_le (abs_nonneg u) (sub_le_self |u| h))

theorem neutral (v : State) (u : ℝ) (q : Level) :
    gain v 0 0 0 = 1 ∧ threshold u 0 q = u := by
  simp [gain, threshold]
  rcases lt_trichotomy u 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul, neg_neg]
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

end LocalModulation

/-! H70-J. Differences between realized write histories on one synapse.
These bounds hold even for arbitrary starting values because clipping is
nonexpansive. Matching tokens need not induce matching writes. -/

theorem synapticTraceWrite_difference_le (r s t u v : ℝ) (hr : r ∈ Set.Icc 0 1) :
    |synapticTraceWrite r s u - synapticTraceWrite r t v| ≤ r * |s - t| + |u - v| := by
  unfold synapticTraceWrite
  refine (abs_max_sub_max_le_max ..).trans ?_
  rw [sub_self, abs_zero]
  have hr₀ := hr.1
  refine max_le (by positivity) ((abs_min_sub_min_le_max ..).trans ?_)
  rw [sub_self, abs_zero, show r * s + u - (r * t + v) = r * (s - t) + (u - v) by ring]
  refine max_le (by positivity) ((abs_add_le ..).trans ?_)
  rw [abs_mul, abs_of_nonneg hr₀]

/-- Project the two writes from each aligned event, for example with
`Prod.fst` and `Prod.snd`. Earlier mismatches decay once per subsequent event. -/
theorem synapticTraceWrite_history_le {α : Type} (r s t : ℝ) (hr : r ∈ Set.Icc 0 1)
    (events : List α) (u v : α → ℝ) :
    |(events.map u).foldl (synapticTraceWrite r) s -
      (events.map v).foldl (synapticTraceWrite r) t| ≤
      r ^ events.length * |s - t| + events.foldl (fun d i => r * d + |u i - v i|) 0 := by
  induction events using List.reverseRecOn with
  | nil => simp
  | append_singleton xs i ih =>
    simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.length_append, List.length_singleton, pow_succ]
    refine (synapticTraceWrite_difference_le _ _ _ _ _ hr).trans ?_
    linarith [mul_le_mul_of_nonneg_left ih hr.1]

/-- Equal subsequent writes allow additional contraction through clipping. -/
theorem synapticTraceWrite_same_suffix (r s t : ℝ) (hr : r ∈ Set.Icc 0 1)
    (writes : List ℝ) :
    |writes.foldl (synapticTraceWrite r) s - writes.foldl (synapticTraceWrite r) t| ≤
      r ^ writes.length * |s - t| := by
  have hz : writes.foldl (fun d _ => r * d) 0 = 0 := by
    induction writes with
    | nil => rfl
    | cons u us ih => simpa using ih
  simpa [hz] using synapticTraceWrite_history_le r s t hr writes id id

/-- The filler control starts from the same trace and closes every write. -/
theorem synapticTraceWrite_vs_closed (r s : ℝ) (hr : r ∈ Set.Icc 0 1) (writes : List ℝ) :
    |writes.foldl (synapticTraceWrite r) s - (closedTraceStep r)^[writes.length] s| ≤
      writes.foldl (fun d u => r * d + |u|) 0 := by
  have hc : (writes.map (fun _ => (0 : ℝ))).foldl (synapticTraceWrite r) s =
      (closedTraceStep r)^[writes.length] s := by
    induction writes generalizing s with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons, List.foldl_cons, ih, List.length_cons,
        Function.iterate_succ_apply, closedTraceStep, synapticTraceStep, zero_mul]
  rw [← hc]
  simpa using synapticTraceWrite_history_le r s s hr writes id (fun _ => 0)

/-! H70-L. The current write uses the prior depression d. Its already
gated contribution u drives the depression for the next write. -/
namespace WriteDepression

noncomputable def contribution (d u : ℝ) : ℝ := (1 - d) * u

noncomputable def load (u : ℝ) : ℝ := |u| / (1 / 100 + |u|)

theorem load_bounds (u : ℝ) : load u ∈ Set.Icc 0 1 := by
  unfold load
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

noncomputable def step (d u : ℝ) : ℝ :=
  15 / 16 * (d + (1 - d) * load u)

theorem step_bounds (d u : ℝ) (hd : d ∈ Set.Icc 0 (15 / 16)) :
    step d u ∈ Set.Icc 0 (15 / 16) := by
  have h : 0 ≤ 1 - d := by linarith [hd.2]
  obtain ⟨lo, hi⟩ := load_bounds u
  unfold step
  constructor
  · exact mul_nonneg (by norm_num) (add_nonneg hd.1 (mul_nonneg h lo))
  · linarith [mul_le_mul_of_nonneg_left hi h]

theorem from_zero_bounds (writes : List ℝ) : writes.foldl step 0 ∈ Set.Icc 0 (15 / 16) := by
  induction writes using List.reverseRecOn with
  | nil => norm_num
  | append_singleton xs u ih => simpa using step_bounds _ u ih

theorem step_pause (d : ℝ) : step d 0 = 15 / 16 * d := by simp [step, load]

theorem recovery (d : ℝ) (n : ℕ) :
    (fun z => step z 0)^[n] d = (15 / 16 : ℝ) ^ n * d := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, step_pause, pow_succ', mul_assoc]

theorem contribution_bounds (d u : ℝ) (hd : d ∈ Set.Icc 0 (15 / 16)) :
    |contribution d u| ∈ Set.Icc (|u| / 16) |u| := by
  rw [contribution, abs_mul, abs_of_nonneg (show 0 ≤ 1 - d by linarith [hd.2])]
  constructor <;> nlinarith [hd.1, hd.2, abs_nonneg u]

/-- Setting d' to zero compares with the original gated write on the same trace. -/
theorem trace_difference_le (r s u d d' : ℝ) (hr : r ∈ Set.Icc 0 1) :
    |synapticTraceWrite r s (contribution d u) - synapticTraceWrite r s (contribution d' u)| ≤
      |d - d'| * |u| := by
  refine (synapticTraceWrite_difference_le _ _ _ _ _ hr).trans ?_
  rw [sub_self, abs_zero, mul_zero, zero_add,
    show contribution d u - contribution d' u = (d' - d) * u by unfold contribution; ring,
    abs_mul, abs_sub_comm d' d]

end WriteDepression

/-! H70-M. Novelty restores part of the locally depressed write. -/
namespace PatternNovelty

open NormedSpace

abbrev Pattern := EuclideanSpace ℝ (Fin 2)

/-- The raw pair (pre, post) and the original gated write before damping.
The Euclidean normalization maps a zero pair to zero. -/
structure Event where
  activity : Pattern
  u : ℝ

structure State where
  a : Pattern
  r : ℝ
  d : ℝ

def State.valid (v : State) : Prop :=
  ‖v.a‖ ≤ 1 ∧ v.r ∈ Set.Icc 0 (1 / 2) ∧ v.d ∈ Set.Icc 0 (15 / 16)

noncomputable def step (v : State) (i : Event) : State :=
  let q := WriteDepression.load i.u
  ⟨(1 - q / 4) • v.a + (q / 4) • normalize i.activity,
    (v.r + (1 - v.r) * q) / 2, WriteDepression.step v.d i.u⟩

private theorem direction_bound (x : Pattern) : ‖normalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (norm_normalize hx).le

theorem step_valid (v : State) (i : Event) (hv : v.valid) : (step v i).valid := by
  obtain ⟨ha, ⟨rl, ru⟩, hd⟩ := hv
  obtain ⟨ql, qu⟩ := WriteDepression.load_bounds i.u
  let q := WriteDepression.load i.u
  have hl : 0 ≤ q / 4 := by unfold q; linarith
  have hu : 0 ≤ 1 - q / 4 := by unfold q; linarith
  refine ⟨?_, ?_, WriteDepression.step_bounds _ _ hd⟩
  · refine (norm_add_le ((1 - q / 4) • v.a) ((q / 4) • normalize i.activity)).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hu]
    linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left (direction_bound i.activity) hl]
  · simp only [step, Set.mem_Icc]
    constructor <;> nlinarith

theorem from_zero_valid (events : List Event) :
    (events.foldl step ⟨0, 0, 0⟩).valid := by
  induction events using List.reverseRecOn with
  | nil => norm_num [State.valid]
  | append_singleton xs i ih => simpa using step_valid _ i ih

noncomputable def novelty (v : State) (x : Pattern) : ℝ := ‖normalize x - v.a‖ ^ 2 / 4

noncomputable def release (v : State) (x : Pattern) : ℝ := (1 - v.r) * novelty v x

/-- Both gates use the state before observing the current write. -/
noncomputable def contribution (v : State) (i : Event) : ℝ :=
  (1 - v.d + v.d * release v i.activity) * i.u

theorem release_bounds (v : State) (x : Pattern) (hv : v.valid) :
    release v x ∈ Set.Icc 0 1 := by
  have h : ‖normalize x - v.a‖ ≤ 2 := by
    linarith [norm_sub_le (normalize x) v.a, direction_bound x, hv.1]
  have hn : novelty v x ∈ Set.Icc 0 1 := by
    unfold novelty
    exact ⟨by positivity, by nlinarith [norm_nonneg (normalize x - v.a)]⟩
  unfold release
  exact ⟨mul_nonneg (by linarith [hv.2.1.2]) hn.1,
    (mul_le_of_le_one_left hn.1 (sub_le_self _ hv.2.1.1)).trans hn.2⟩

theorem contribution_bounds (v : State) (i : Event) (hv : v.valid) :
    |contribution v i| ∈ Set.Icc |WriteDepression.contribution v.d i.u| |i.u| := by
  obtain ⟨gl, gu⟩ := release_bounds v i.activity hv
  have hd : 0 ≤ 1 - v.d := by linarith [hv.2.2.2]
  have hlo := mul_nonneg hv.2.2.1 gl
  have hhi := mul_le_of_le_one_right hv.2.2.1 gu
  simp only [contribution, WriteDepression.contribution, abs_mul, abs_of_nonneg hd,
    abs_of_nonneg (add_nonneg hd hlo)]
  exact ⟨mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hlo) (abs_nonneg _),
    mul_le_of_le_one_left (abs_nonneg _) (by linarith)⟩

/-- The pattern can recur at any positive rescaling and each write can
have its own magnitude. A zero load leaves the mismatch unchanged. -/
theorem repeated_novelty (v : State) (x : Pattern) (events : List Event)
    (same : ∀ i ∈ events, normalize i.activity = normalize x) :
    novelty (events.foldl step v) x =
      (events.map fun i => (1 - WriteDepression.load i.u / 4) ^ 2).prod * novelty v x := by
  induction events generalizing v with
  | nil => simp
  | cons i xs ih =>
    have h : normalize x - (step v i).a =
        (1 - WriteDepression.load i.u / 4) • (normalize x - v.a) := by
      simp only [step, same i (List.mem_cons_self ..)]
      module
    rw [List.foldl_cons, ih _ (fun j hj => same j (List.mem_cons_of_mem _ hj)),
      List.map_cons, List.prod_cons, novelty, novelty, h, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring

/-- Once depression is positive, two patterns change a common nonzero write
differently exactly when their distances from the stored direction differ. -/
theorem contribution_eq_iff (v : State) (x y : Pattern) (u : ℝ)
    (hv : v.valid) (hd : 0 < v.d) (hu : u ≠ 0) :
    contribution v ⟨x, u⟩ = contribution v ⟨y, u⟩ ↔ novelty v x = novelty v y := by
  have hr : 1 - v.r ≠ 0 := by linarith [hv.2.1.2]
  simp only [contribution, release, mul_left_inj' hu, add_right_inj, mul_right_inj' hd.ne',
    mul_right_inj' hr]

/-- Magnitude and normalized direction fully determine the novelty state.
The signed synaptic trace itself is separate and may still differ. -/
theorem same_local_history (v : State) (xs ys : List Event)
    (same : List.Forall₂ (fun i j : Event => normalize i.activity = normalize j.activity ∧
      |i.u| = |j.u|) xs ys) : xs.foldl step v = ys.foldl step v := by
  induction same generalizing v with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    simp only [step, WriteDepression.step, WriteDepression.load, h.1, h.2]

/-- With the final pair fixed, rows index its key's original position and
columns its value's original position. Compare separated with paired cases. -/
noncomputable def positionContrast (score : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (score 0 1 + score 1 0 - score 0 0 - score 1 1) / 2

theorem positionContrast_invariant (score : Fin 2 → Fin 2 → ℝ) (row col : Fin 2 → ℝ) :
    positionContrast (fun i j => score i j + row i + col j) = positionContrast score := by
  unfold positionContrast
  ring

theorem positionContrast_additive (row col : Fin 2 → ℝ) :
    positionContrast (fun i j => row i + col j) = 0 := by
  simpa [positionContrast] using positionContrast_invariant (fun _ _ => 0) row col

open scoped InnerProductSpace in
/-- With raw and depressed magnitude weights p and h, the last two terms
isolate reweighting by depression and attenuation by refractoriness. -/
theorem weighted_release_decomposition (v : State) (x : Pattern) (p h : ℝ) :
    let y := normalize x
    h * release v x =
      p * ‖y‖ ^ 2 / 4 + p * ‖v.a‖ ^ 2 / 4 - p * ⟪y, v.a⟫_ℝ / 2 +
      (h - p) * novelty v x - h * v.r * novelty v x := by
  simp only [release, novelty, norm_sub_sq_real]
  ring

end PatternNovelty

/-! H70-N. A local linear predictor learns from the raw residual.
Only the write gate uses the clipped prediction. -/
namespace ActivityPrediction

open scoped InnerProductSpace
abbrev Features (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

noncomputable def step (x : Features n) (y : ℝ) (b : Features n) : Features n :=
  b + ((y - ⟪b, x⟫_ℝ) / (1 / 100 + ‖x‖ ^ 2)) • x

noncomputable def factor (x : Features n) : ℝ := (1 / 100) / (1 / 100 + ‖x‖ ^ 2)

theorem factor_bounds (x : Features n) : factor x ∈ Set.Ioc 0 1 := by
  unfold factor
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [sq_nonneg ‖x‖]

theorem factor_lt_one (x : Features n) (hx : x ≠ 0) : factor x < 1 := by
  unfold factor
  rw [div_lt_iff₀ (by positivity), one_mul]
  exact lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr hx))

theorem residual_step (x b : Features n) (y : ℝ) :
    y - ⟪step x y b, x⟫_ℝ = factor x * (y - ⟪b, x⟫_ℝ) := by
  rw [step, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, factor]
  have h : 0 < 1 / 100 + ‖x‖ ^ 2 := by positivity
  field_simp
  ring

/-- This geometric decay is specific to repetitions of the same (x, y). -/
theorem repeated_residual (x b : Features n) (y : ℝ) (k : ℕ) :
    y - ⟪(step x y)^[k] b, x⟫_ℝ = factor x ^ k * (y - ⟪b, x⟫_ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', residual_step, ih, pow_succ', mul_assoc]

/-- On a shared example the target cancels from the coefficient difference. -/
theorem step_difference (x b c : Features n) (y : ℝ) :
    step x y b - step x y c = b - c - (⟪b - c, x⟫_ℝ / (1 / 100 + ‖x‖ ^ 2)) • x := by
  rw [step, step, inner_sub_left]
  module

theorem step_difference_sq (x b c : Features n) (y : ℝ) :
    ‖step x y b - step x y c‖ ^ 2 = ‖b - c‖ ^ 2 -
      (2 / 100 + ‖x‖ ^ 2) / (1 / 100 + ‖x‖ ^ 2) ^ 2 * ⟪b - c, x⟫_ℝ ^ 2 := by
  rw [step_difference, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have h : 0 < 1 / 100 + ‖x‖ ^ 2 := by positivity
  field_simp
  ring

noncomputable def learn (events : List (Features n × ℝ)) (b : Features n) : Features n :=
  events.foldl (fun w i => step i.1 i.2 w) b

/-- Two predictors see the same local vectors and targets in the same order. -/
theorem learn_distance_le (events : List (Features n × ℝ)) (b c : Features n) :
    ‖learn events b - learn events c‖ ≤ ‖b - c‖ := by
  induction events generalizing b c with
  | nil => exact le_rfl
  | cons i xs ih =>
    refine (ih (step i.1 i.2 b) (step i.1 i.2 c)).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [step_difference_sq]
    exact sub_le_self _ (by positivity)

/-- A difference orthogonal to every observed input persists unchanged. -/
theorem learn_difference_orthogonal (events : List (Features n × ℝ)) (b c : Features n)
    (orth : ∀ i ∈ events, ⟪b - c, i.1⟫_ℝ = 0) :
    learn events b - learn events c = b - c := by
  induction events using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs i ih =>
    have same := ih (fun j hj => orth j (List.mem_append_left _ hj))
    unfold learn at same ⊢
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, step_difference,
      same, orth i (by simp), zero_div, zero_smul, sub_zero]

noncomputable def clip (z : ℝ) : ℝ := max (-1) (min 1 z)

noncomputable def gate (y z : ℝ) : ℝ := |y - clip z| / 2

theorem gate_bounds (y z : ℝ) (hy : y ∈ Set.Icc (-1) 1) : gate y z ∈ Set.Icc 0 1 := by
  have lo : -1 ≤ clip z := le_max_left _ _
  have hi : clip z ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  unfold gate
  refine ⟨by positivity, (div_le_iff₀ (by norm_num)).mpr (abs_le.mpr ?_)⟩
  constructor <;> linarith [hy.1, hy.2]

/-- Clipping can leave the error unchanged when both predictions saturate. -/
theorem repeated_gate_le (x b : Features n) (y : ℝ) (hy : y ∈ Set.Icc (-1) 1) :
    gate y ⟪step x y b, x⟫_ℝ ≤ gate y ⟪b, x⟫_ℝ := by
  have mono : Monotone clip := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
  have fixed : clip y = y := by rw [clip, min_eq_right hy.2, max_eq_right hy.1]
  obtain ⟨lo, hi⟩ := factor_bounds x
  have h := residual_step x b y
  let z := ⟪b, x⟫_ℝ
  let z' := ⟪step x y b, x⟫_ℝ
  change y - z' = factor x * (y - z) at h
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  apply abs_le.mpr
  rcases le_total z y with hz | hz
  · have a := mono (show z ≤ z' by nlinarith)
    have b := mono (show z' ≤ y by nlinarith)
    constructor <;> linarith [abs_nonneg (y - clip z), le_abs_self (y - clip z)]
  · have a := mono (show z' ≤ z by nlinarith)
    have b := mono (show y ≤ z' by nlinarith)
    constructor <;> linarith [abs_nonneg (y - clip z), neg_le_abs (y - clip z)]

noncomputable def contribution (d u y z : ℝ) : ℝ := (1 - d + d * gate y z) * u

private theorem contribution_abs (d u y z : ℝ) (hd : d ∈ Set.Icc 0 (15 / 16)) :
    |contribution d u y z| = (1 - d + d * gate y z) * |u| := by
  have hg : 0 ≤ gate y z := by unfold gate; positivity
  rw [contribution, abs_mul, abs_of_nonneg (add_nonneg (by linarith [hd.2]) (mul_nonneg hd.1 hg))]

theorem contribution_bounds (d u y z : ℝ) (hd : d ∈ Set.Icc 0 (15 / 16))
    (hy : y ∈ Set.Icc (-1) 1) :
    |contribution d u y z| ∈ Set.Icc |WriteDepression.contribution d u| |u| := by
  obtain ⟨gl, gu⟩ := gate_bounds y z hy
  rw [contribution_abs _ _ _ _ hd, WriteDepression.contribution, abs_mul,
    abs_of_nonneg (show 0 ≤ 1 - d by linarith [hd.2])]
  exact ⟨mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hd.1 gl)) (abs_nonneg _),
    mul_le_of_le_one_left (abs_nonneg _) (by linarith [mul_le_of_le_one_right hd.1 gu])⟩

theorem contribution_strict (d u y z y' z' : ℝ) (hd : d ∈ Set.Ioc 0 (15 / 16)) (hu : u ≠ 0)
    (h : |y - clip z| < |y' - clip z'|) :
    |contribution d u y z| < |contribution d u y' z'| := by
  have hd' : d ∈ Set.Icc 0 (15 / 16) := ⟨hd.1.le, hd.2⟩
  rw [contribution_abs _ _ _ _ hd', contribution_abs _ _ _ _ hd']
  exact mul_lt_mul_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h (by norm_num)) hd.1) _) (abs_pos.mpr hu)

end ActivityPrediction

/-! H70-O. Local leave-one-out error and matched redistributions between
two writes of the same sign at one target, after accounting for clipping. -/
namespace SynapticCredit

open ActivityPrediction

noncomputable def score (y z c : ℝ) : ℝ := |y - clip z| - |y - clip (z - c)|

theorem score_pos_iff (y z c : ℝ) :
    0 < score y z c ↔ |y - clip (z - c)| < |y - clip z| := sub_pos

theorem score_abs_le (y z c : ℝ) : |score y z c| ≤ |c| := by
  unfold score
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  unfold clip
  refine (abs_max_sub_max_le_max ..).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max ..).trans ?_)
  rw [sub_self, abs_zero, sub_sub_cancel]
  exact max_le (abs_nonneg _) le_rfl

theorem score_eq_zero_of_same_clip (y z c : ℝ) (h : clip z = clip (z - c)) :
    score y z c = 0 := by rw [score, h, sub_self]

/-- a and b are the starting magnitudes. w and v are their individual caps. -/
noncomputable def delta (a b w v : ℝ) : ℝ := min (min a (w - a)) (min b (v - b))

def feasible (a b w v d : ℝ) : Prop :=
  a + d ∈ Set.Icc 0 w ∧ b - d ∈ Set.Icc 0 v

theorem delta_nonneg {a b w v : ℝ} (ha : a ∈ Set.Icc 0 w) (hb : b ∈ Set.Icc 0 v) :
    0 ≤ delta a b w v :=
  le_min (le_min ha.1 (sub_nonneg.mpr ha.2)) (le_min hb.1 (sub_nonneg.mpr hb.2))

/-- Both directions are admissible exactly up to the symmetric radius. -/
theorem feasible_both_iff (a b w v d : ℝ) :
    feasible a b w v d ∧ feasible a b w v (-d) ↔ |d| ≤ delta a b w v := by
  simp only [feasible, Set.mem_Icc, delta, le_min_iff, abs_le]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

theorem delta_feasible {a b w v : ℝ} (ha : a ∈ Set.Icc 0 w) (hb : b ∈ Set.Icc 0 v) :
    feasible a b w v (delta a b w v) ∧ feasible a b w v (-(delta a b w v)) :=
  (feasible_both_iff ..).mpr (abs_of_nonneg (delta_nonneg ha hb)).le

/-- The two controls preserve the sum and have the same L1 displacement. -/
theorem matched_shifts (a b d : ℝ) :
    (a + d) + (b - d) = a + b ∧ (a - d) + (b + d) = a + b ∧
    |(a + d) - a| + |(b - d) - b| = 2 * |d| ∧
    |(a - d) - a| + |(b + d) - b| = 2 * |d| := by
  simp [two_mul]

theorem weighted_difference (a b d s₁ s₂ : ℝ) :
    (s₁ * (a + d) + s₂ * (b - d)) - (s₁ * (a - d) + s₂ * (b + d)) =
      2 * d * (s₁ - s₂) := by ring

theorem weighted_delta_nonneg {a b w v s₁ s₂ : ℝ}
    (ha : a ∈ Set.Icc 0 w) (hb : b ∈ Set.Icc 0 v) (hs : s₂ ≤ s₁) :
    let d := delta a b w v
    0 ≤ (s₁ * (a + d) + s₂ * (b - d)) - (s₁ * (a - d) + s₂ * (b + d)) := by
  dsimp only
  rw [weighted_difference]
  exact mul_nonneg (mul_nonneg (by norm_num) (delta_nonneg ha hb)) (sub_nonneg.mpr hs)

end SynapticCredit

end NERVA.Token
