import Mathlib

namespace NERVA.Token

/-- Real-arithmetic form of one bounded transient edge update. -/
noncomputable def synapticTraceStep (retention trace write pre post polarity : ℝ) : ℝ :=
  max (-(9 / 10)) (min (9 / 10)
    (retention * trace + write * (9 / 40 * polarity * pre * post)))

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
  unfold synapticTraceStep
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

end NERVA.Token
