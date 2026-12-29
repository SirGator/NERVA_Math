module

public import NERVA.Development.Complementary
public import Mathlib.Tactic.Linarith

/-!
# Local feedback and the magnitude of the initial contact

The first coordinate is activity of the candidate during feedback.
The second is activity of the receiver during the preceding interval.
These results concern a fixed sequence of observations in real arithmetic.
Neither a winner nor the existence of an active receiver is assumed by
the online moment identities.
-/

@[expose] public section

namespace NERVA.Development.Feedback
open ActivityFormation
noncomputable section

def scale (a b : ℝ) (p : Pair) : Pair := (a*p.1, b*p.2)

def scaled (a b : ℝ) (s : Window) : Window :=
  ⟨s.n, a*s.mx, b*s.my, (a*b)*s.co⟩

theorem step (a b : ℝ) (s : Window) (p : Pair) :
    add (scaled a b s) (scale a b p) = scaled a b (add s p) := by
  simp only [scale, scaled, add]
  congr 1 <;> ring

private theorem run (a b : ℝ) (s : Window) (xs : List Pair) :
    (xs.map (scale a b)).foldl add (scaled a b s) = scaled a b (xs.foldl add s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    rw [List.map_cons, List.foldl_cons, step, ih, List.foldl_cons]

/-- Every sample is processed once in its original position. -/
theorem co_moment (a b : ℝ) (xs : List Pair) :
    (collect (xs.map (scale a b))).co = a*b*(collect xs).co := by
  have h := run a b empty xs
  have h0 : scaled a b empty = empty := by simp [scaled, empty]
  rw [h0] at h
  exact congrArg Window.co h

def corr (c u v : ℝ) := c / Real.sqrt (u*v)

/-- The normalized match of a given pair is independent of the two gains.
Application to a stream uses `co_moment` with (a,b), (a,a) and (b,b). -/
theorem same_correlation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c u v : ℝ) :
    corr (a*b*c) (a*a*u) (b*b*v) = corr c u v := by
  unfold corr
  rw [show a*a*u*(b*b*v) = (a*b)^2*(u*v) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_pos ha hb).le, mul_div_mul_left _ _ (mul_pos ha hb).ne']

/-- In a binary emission model p and q are event frequencies and t the
observed joint frequency. No independence is assumed. -/
def covariance (a b p q t : ℝ) := a*b*t - (a*p)*(b*q)

theorem evidence {a b p q t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < covariance a b p q t ↔ p*q < t := by
  rw [show covariance a b p q t = (a*b)*(t-p*q) by unfold covariance; ring]
  exact (mul_pos_iff_of_pos_left (mul_pos ha hb)).trans (sub_pos)

theorem perfect {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : p < 1) :
    0 < covariance a b p p p ∧
    corr (covariance a b p p p) (a*a*(p*(1-p))) (b*b*(p*(1-p))) = 1 := by
  have hv := mul_pos hp (sub_pos.mpr hq)
  have hc : covariance a b p p p = a*b*(p*(1-p)) := by unfold covariance; ring
  rw [hc, same_correlation ha hb]
  exact ⟨mul_pos (mul_pos ha hb) hv, by
    unfold corr
    rw [← sq, Real.sqrt_sq hv.le, div_self hv.ne']⟩

def strength (cap ε c u : ℝ) := min cap (max 0 (c / (u + ε)))

/-- Even a perfect match cannot reach a positive target gain when the
receiver rises by at most that fraction of the incoming response. -/
theorem weak_when_matched {a b v ε w : ℝ} (cap : ℝ)
    (ha : 0 < a) (hv : 0 < v) (he : 0 < ε) (hw : 0 < w) (hb : b ≤ w*a) :
    strength cap ε (a*b*v) (a*a*v) < w := by
  apply lt_of_le_of_lt (min_le_right _ _)
  apply max_lt hw
  rw [div_lt_iff₀ (by positivity : 0 < a*a*v + ε)]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha.le) hv.le
  linarith [mul_pos hw he]

/-- The precise criterion also includes the penalty for rare events. -/
theorem reaches {a b v ε w cap : ℝ}
    (ha : 0 < a) (hv : 0 < v) (he : 0 < ε) (hw : 0 < w) (hc : w ≤ cap) :
    w ≤ strength cap ε (a*b*v) (a*a*v) ↔ w*a + w*ε/(a*v) ≤ b := by
  unfold strength
  rw [le_min_iff, and_iff_right hc, le_max_iff, or_iff_right (not_le.mpr hw),
    le_div_iff₀ (by positivity : 0 < a*a*v + ε),
    ← le_sub_iff_add_le', div_le_iff₀ (mul_pos ha hv)]
  constructor <;> intro h <;> linarith

end
end NERVA.Development.Feedback
