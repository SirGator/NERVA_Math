module

public import NERVA.Dynamics.CellSelectivity

/-!
# A signed pair of paths after a retained scalar input

The two nonnegative afferents A and B have independent strengths in
[9/10, 11/10] when present. The earlier one has effective retention w.
These bounds concern a feed-forward response to the scalar w*A+B.
-/
@[expose] public section

namespace NERVA.Dynamics.DelayedInteraction

noncomputable section

def present (a : ℝ) : Prop := 9/10 ≤ a ∧ a ≤ 11/10

/-- At sufficiently low retention, a weak pair can present the same
current as a single stronger late input. Even an arbitrary deterministic
subsequent function of this scalar cannot tell these observations apart. -/
theorem collision {w : ℝ} (h : 0 ≤ w) (small : w ≤ 2/9)
    {Y : Type} (f : ℝ → Y) :
    ∃ b, present b ∧ f (w * (9/10) + 9/10) = f b := by
  refine ⟨_, ?_, rfl⟩
  unfold present
  constructor <;> linarith

/-- Two ordinary ReLU relays. The second relay sends inhibition with
twice the magnitude. The reference response has zero memory. -/
def response (r x : ℝ) : ℝ :=
  max 0 (max 0 x - 2 * max 0 (x - (1+r)/2))

theorem form {x : ℝ} (r : ℝ) (hx : 0 ≤ x) :
    response r x = max 0 (min x (1+r-x)) := by
  unfold response
  rw [max_eq_right hx]
  rcases le_total x ((1+r)/2) with h | h
  · rw [max_eq_left (by linarith : x-(1+r)/2 ≤ 0), min_eq_left (by linarith : x ≤ 1+r-x)]
    ring_nf
  · rw [max_eq_right (by linarith : 0 ≤ x-(1+r)/2), min_eq_right (by linarith : 1+r-x ≤ x)]
    ring_nf

/-- A fixed pair of relays suffices across all delays for which w ≥ r.
Both singles and both equal-input cases have a shared absolute bound. -/
theorem ranges {r w a b : ℝ} (hr : 0 ≤ r) (hw : r ≤ w) (hw' : w ≤ 1)
    (ha : present a) (hb : present b) :
    max (response r 0) (response r (w*a+b)) ≤ (1+r)/10 ∧
      r-1/10 ≤ min (response r (w*a)) (response r b) := by
  rcases ha with ⟨ha, ha'⟩
  rcases hb with ⟨hb, hb'⟩
  have hw0 := hr.trans hw
  have hwa : 9/10*r ≤ w*a := by nlinarith
  have hwa' : w*a ≤ 11/10 := by nlinarith
  have wa0 : 0 ≤ w*a := by linarith
  rw [form r le_rfl, form r (by linarith : 0 ≤ w*a+b), form r wa0, form r (by linarith : 0 ≤ b)]
  constructor
  · apply max_le
    · exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    · exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))
  · apply le_min
    · exact le_max_of_le_right (le_min (by linarith) (by linarith))
    · exact le_max_of_le_right (le_min (by linarith) (by linarith))

/-- The gap opens strictly above the collision limit, with one common
competitor at 11 r / 20 for all allowed strengths and retentions. -/
theorem separator {r w a b : ℝ} (hr : 2/9 < r) (hw : r ≤ w) (hw' : w ≤ 1)
    (ha : present a) (hb : present b) :
    max (response r 0) (response r (w*a+b)) < 11*r/20 ∧
      11*r/20 < min (response r (w*a)) (response r b) := by
  obtain ⟨upper, lower⟩ := ranges (by linarith : 0 ≤ r) hw hw' ha hb
  exact ⟨upper.trans_lt (by linarith), lt_of_lt_of_le (by linarith) lower⟩

/-- The constants used by the shared runtime witness. -/
theorem measured_gap {w a b : ℝ} (hw : 3/10 ≤ w) (hw' : w ≤ 1)
    (ha : present a) (hb : present b) :
    max (response (3/10) 0) (response (3/10) (w*a+b)) + 35/1000 ≤ 165/1000 ∧
    165/1000 + 35/1000 ≤ min (response (3/10) (w*a)) (response (3/10) b) := by
  obtain ⟨upper, lower⟩ := ranges (by norm_num : (0:ℝ) ≤ 3/10) hw hw' ha hb
  constructor <;> linarith

end
end NERVA.Dynamics.DelayedInteraction
