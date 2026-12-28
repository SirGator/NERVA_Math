module

public import NERVA.Development.RecruitmentLevel

/-!
# Response means at an existing signed contact

The signed evidence used for growth and the actual change of an existing
weight have different denominators. In one fixed window the response mean
alone does not determine the direction in which a larger level fraction
changes a weight. The results are about a single proposed update. A later
shared cap can couple the receiving cell's contacts.
-/

@[expose] public section

namespace NERVA.Development.UpdateLevel
open RecruitmentLevel
noncomputable section

/-- Proposed magnitude before the caps on a contact and on a receiver.
Here v already includes the positive regularizer. -/
def step (a v c m d p η w : ℝ) : ℝ :=
  w + η * p * evidence a c m d / energy a v m

/-- The part of the mean difference not fitted by the centered slope. -/
def residual (v c m d : ℝ) : ℝ := d - m * c / v

theorem step_change {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 < v)
    (c m d p η w : ℝ) :
    step b v c m d p η w - step a v c m d p η w =
      η * p * (b-a) * m * v * residual v c m d /
        (energy a v m * energy b v m) := by
  have ha' : 0 < energy a v m := by unfold energy; positivity
  have hb' : 0 < energy b v m := by unfold energy; positivity
  unfold step residual
  field_simp
  unfold evidence energy
  ring

/-- A nonnegative residual pushes excitation up and inhibition down when
the source mean is nonnegative. Strict inequalities need not survive clipping. -/
theorem signed_change {a b v c m d η : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hv : 0 < v)
    (hm : 0 ≤ m) (hη : 0 ≤ η) (hr : 0 ≤ residual v c m d) (w : ℝ) :
    step a v c m d 1 η w ≤ step b v c m d 1 η w ∧
    step b v c m d (-1) η w ≤ step a v c m d (-1) η w := by
  have hb := ha.trans hab
  have hp : 0 < energy a v m := by unfold energy; positivity
  have hq : 0 < energy b v m := by unfold energy; positivity
  have gap := sub_nonneg.mpr hab
  constructor
  · rw [← sub_nonneg, step_change ha hb hv]
    positivity
  · rw [← sub_nonpos, step_change ha hb hv]
    have h : 0 ≤ η * (b-a) * m * v * residual v c m d /
        (energy a v m * energy b v m) := by positivity
    simpa only [mul_neg_one, neg_mul, neg_div] using neg_nonpos.mpr h

/-- A gain in one unnormalized weight can become a strict loss after
normalizing all the incoming magnitudes to a common budget. -/
def share (budget mass w : ℝ) : ℝ := w * budget / max budget mass

theorem shared_cap :
    (1:ℝ)/10 < 11/100 ∧ share 1 (6/5) (11/100) < share 1 1 (1/10) := by
  norm_num [share, max_def]

/-- From x = 0,1 and response differences -1,2 we get m = d = 1/2,
covariance 3/4, source variance 1/4. Even with a positive mean difference
the excitatory step drops when a increases. Use a penalty of 1/100. -/
theorem positive_mean_example :
    residual (26/100) (3/4) (1/2) (1/2) < 0 ∧
    step 1 (26/100) (3/4) (1/2) (1/2) 1 (1/100) (1/10) <
    step 0 (26/100) (3/4) (1/2) (1/2) 1 (1/100) (1/10) := by
  norm_num [residual, step, evidence, energy]

end
end NERVA.Development.UpdateLevel
