import Token.Memory.LocalWrite

/-!
# H83 · Prediction at the last qualifying source peak

The detector is exactly H82. An input (x, p) contains the newly observed
activity and a prediction of its signed change made before that observation.
The predictor itself is external to this local real-arithmetic model.
-/

namespace NERVA.Token.PredictedWrite

noncomputable section

/-- ε stabilizes the denominator. The detector threshold remains c.ε. -/
def contrast (ε d p : ℝ) := (|d - p| - |d + p|) / (|d| + |p| + ε)

def factor (ε d p : ℝ) := 3/4 + contrast ε d p / 4

theorem factor_bounds {ε : ℝ} (hε : 0 < ε) (d p : ℝ) :
    factor ε d p ∈ Set.Ioo (1/2 : ℝ) 1 := by
  have pos : 0 < |d| + |p| + ε := by positivity
  have sub : |d - p| ≤ |d| + |p| := by
    simpa [sub_eq_add_neg] using abs_add_le d (-p)
  have lo : -1 < contrast ε d p :=
    (lt_div_iff₀ pos).mpr (by linarith [abs_nonneg (d - p), abs_add_le d p])
  have hi : contrast ε d p < 1 :=
    (div_lt_iff₀ pos).mpr (by linarith [abs_nonneg (d + p)])
  unfold factor
  constructor <;> linarith

theorem contrast_flip (ε d p : ℝ) : contrast ε d (-p) = -contrast ε d p := by
  rw [contrast, contrast, sub_neg_eq_add, ← sub_eq_add_neg, abs_neg, ← neg_sub, neg_div]

/-- The two factors average to 3/4 for every pair on a common trajectory. -/
theorem factor_flip (ε d p : ℝ) : factor ε d (-p) = 3/2 - factor ε d p := by
  unfold factor
  rw [contrast_flip]
  ring

theorem opposite_iff {ε : ℝ} (hε : 0 < ε) (d p : ℝ) :
    factor ε d (-p) < factor ε d p ↔ d * p < 0 := by
  have test : factor ε d (-p) < factor ε d p ↔ 0 < contrast ε d p := by
    rw [factor_flip, factor]
    constructor <;> intro h <;> linarith
  rw [test, contrast, div_pos_iff_of_pos_right (by positivity), sub_pos, ← sq_lt_sq]
  constructor <;> intro h <;> nlinarith

structure State where
  detector : LocalWrite.State
  held : ℝ

def start (h : ℝ) : State := ⟨LocalWrite.start h, 3/4⟩

variable (c : LocalWrite.Config)

def qualifies (s : State) (x : ℝ) : Bool :=
  let d := LocalWrite.motion s.detector x
  decide (c.ε < d ∧ d = LocalWrite.peak c s.detector x)

def step (ε : ℝ) (s : State) (input : ℝ × ℝ) : State :=
  ⟨LocalWrite.step c s.detector input.1,
   if qualifies c s input.1 then factor ε (input.1 - s.detector.previous) input.2 else s.held⟩

/-- A qualifying peak replaces any earlier factor and cannot itself fire. -/
theorem capture (ε : ℝ) (s : State) (x p : ℝ) (hit : qualifies c s x = true) :
    LocalWrite.release c s.detector x = false ∧
      (step c ε s (x, p)).held = factor ε (x - s.detector.previous) p := by
  have h := of_decide_eq_true hit
  have high : c.ρ * s.detector.peak ≤ LocalWrite.motion s.detector x :=
    (le_max_right _ _).trans_eq h.2.symm
  exact ⟨(LocalWrite.peak_then_pause c s.detector x h.1 high).1, by simp [step, hit]⟩

theorem hold (ε : ℝ) (s : State) (x p : ℝ) (miss : qualifies c s x = false) :
    (step c ε s (x, p)).held = s.held := by
  simp [step, miss]

theorem held_bounds {ε : ℝ} (hε : 0 < ε) (s : State)
    (hs : s.held ∈ Set.Ioo (1/2 : ℝ) 1) (xs : List (ℝ × ℝ)) :
    (xs.foldl (step c ε) s).held ∈ Set.Ioo (1/2 : ℝ) 1 := by
  induction xs generalizing s with
  | nil => exact hs
  | cons input rest ih =>
    apply ih
    simp only [step]
    split
    · exact factor_bounds hε _ _
    · exact hs

def mirror (s : State) : State := ⟨s.detector, 3/2 - s.held⟩

/-- Even after many peaks, flipping the predictions leaves the detector
unchanged and mirrors the held factor, provided the activities stay fixed. -/
theorem mirror_history (ε : ℝ) (h : ℝ) (xs : List (ℝ × ℝ)) :
    (xs.map fun z => (z.1, -z.2)).foldl (step c ε) (start h) =
      mirror (xs.foldl (step c ε) (start h)) := by
  induction xs using List.reverseRecOn with
  | nil => norm_num [mirror, start]
  | append_singleton xs z ih =>
    simp only [List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons,
      List.foldl_nil, ih]
    generalize xs.foldl (step c ε) (start h) = s
    have same : qualifies c (mirror s) z.1 = qualifies c s z.1 := rfl
    cases hit : qualifies c s z.1 <;> simp [step, same, hit, factor_flip] <;> rfl

/-- The stored value from before the release scales each outgoing edge.
The current prediction is not an input of this write. -/
def write (s : State) (x trace scale gate post polarity : ℝ) : ℝ :=
  LocalWrite.write c s.detector x trace (scale * s.held * gate) post polarity

theorem released (s : State) (x trace scale gate post polarity : ℝ)
    (fire : LocalWrite.release c s.detector x = true) :
    write c s x trace scale gate post polarity =
      synapticTraceWrite 1 trace
        (s.held * (scale * gate * (9/40 * polarity * s.detector.reference * post))) := by
  rw [write, (LocalWrite.commit c s.detector x fire ..).1, synapticTraceStep]
  congr 1
  ring

/-- u is the same unmodulated write, including the calibrated scale.
Clipping can erase a strict difference, so this comparison is before clipping. -/
theorem contribution_iff {ε : ℝ} (hε : 0 < ε) (d p u : ℝ) (hu : u ≠ 0) :
    |factor ε d (-p) * u| < |factor ε d p * u| ↔ d * p < 0 := by
  have pos (v : ℝ) : 0 < factor ε d v :=
    lt_trans (by norm_num) (factor_bounds hε d v).1
  rw [abs_mul, abs_mul, abs_of_pos (pos (-p)), abs_of_pos (pos p),
    mul_lt_mul_iff_left₀ (abs_pos.mpr hu), opposite_iff hε]

/-- On the same prior trace and base contribution, clipping preserves
the weak ordering of absolute changes, including at the saturation limits. -/
theorem clipped_le (trace u a b : ℝ) (ht : trace ∈ Set.Icc (-(9/10)) (9/10))
    (ha : 0 ≤ a) (hab : a ≤ b) :
    |synapticTraceWrite 1 trace (a*u) - trace| ≤ |synapticTraceWrite 1 trace (b*u) - trace| := by
  have mono : Monotone (synapticTraceWrite 1 trace) := by
    intro x y hxy
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have zero : synapticTraceWrite 1 trace 0 = trace := by
    simp [synapticTraceWrite, min_eq_right ht.2, max_eq_right ht.1]
  rcases le_total 0 u with hu | hu
  · have lower := zero.ge.trans (mono (mul_nonneg ha hu))
    have order := mono (mul_le_mul_of_nonneg_right hab hu)
    rw [abs_of_nonneg (sub_nonneg.mpr lower), abs_of_nonneg (sub_nonneg.mpr (lower.trans order))]
    exact sub_le_sub_right order _
  · have upper := (mono (mul_nonpos_of_nonneg_of_nonpos ha hu)).trans zero.le
    have order := mono (mul_le_mul_of_nonpos_right hab hu)
    rw [abs_of_nonpos (sub_nonpos.mpr upper), abs_of_nonpos (sub_nonpos.mpr (order.trans upper))]
    exact neg_le_neg (sub_le_sub_right order _)

end
end NERVA.Token.PredictedWrite
