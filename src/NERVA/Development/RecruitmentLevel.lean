module

public import NERVA.Development.Exposure

/-!
# Local recruitment when adjusting a constant response has a cost

One contact predicts a free-to-paired difference from a signed source.
The receiver can explain part of a persistent difference separately.
The penalty on this adjustment determines how much the means influence
both the signed evidence and the normalization. All moments are population
moments. This is a local linear surrogate on a fixed observation window.
-/

@[expose] public section

namespace NERVA.Development.RecruitmentLevel
open ActivityFormation Complementary
noncomputable section

/-- At zero use the centered co-moment, at one use the raw product. -/
def evidence (a c m d : ℝ) : ℝ := c + a * m * d

def energy (a v m : ℝ) : ℝ := v + a * m^2

/-- The measured co-moment and means already suffice. The same identity
on pairs (x,x) gives the energy term before adding the regularizer. -/
theorem mixture (xs : List Pair) (a : ℝ) :
    (collect xs).co + a * xs.length * (collect xs).mx * (collect xs).my =
      (1-a) * (collect xs).co + a * (xs.map (fun p => p.1 * p.2)).sum := by
  rw [(Exposure.raw xs).2.2]
  ring

/-- c is the covariance of source and difference, v is the source
variance plus the positive contact penalty, p is the source polarity.
The variance of the difference itself is constant and omitted. -/
def loss (t v c m d p w b : ℝ) : ℝ :=
  v*w^2 - 2*p*w*c + (d - p*w*m - b)^2 + t*b^2

def reduced (a v c m d p w : ℝ) : ℝ :=
  energy a v m*w^2 - 2*p*w*evidence a c m d + a*d^2

/-- t is the cost of the freely adjustable level b. Eliminating b gives
a = t/(1+t), and a nonnegative remainder measures the exact loss gap. -/
theorem eliminate {p t : ℝ} (hp : p^2 = 1) (ht : 0 ≤ t) (v c m d w b : ℝ) :
    loss t v c m d p w b =
      reduced (t/(1+t)) v c m d p w +
        (1+t)*(b - (d-p*w*m)/(1+t))^2 := by
  have hn : 0 < 1+t := by positivity
  unfold loss reduced energy evidence
  field_simp
  ring_nf
  simp only [hp]
  ring

/-- The best correction to a constant response is local. -/
theorem bestLevel {p t : ℝ} (hp : p^2 = 1) (ht : 0 ≤ t) (v c m d w b : ℝ) :
    loss t v c m d p w ((d-p*w*m)/(1+t)) ≤ loss t v c m d p w b := by
  rw [eliminate hp ht, eliminate hp ht]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact le_add_of_nonneg_right (by positivity)

/-- For eligible sources p*g > 0, the optimum p*g/q is a valid magnitude
before a weight cap. The decrease equals the square of the ranking score. -/
theorem decrease {q : ℝ} (hq : 0 < q) (g p w : ℝ) :
    q*w^2 - 2*p*g*w = q*(w-p*g/q)^2 - (score p g q)^2 := by
  unfold score
  rw [div_pow, Real.sq_sqrt hq.le]
  field_simp
  ring

/-- Without positive signed evidence no nonnegative magnitude can help. -/
theorem ineligible {p g q w : ℝ} (h : p*g ≤ 0) (hq : 0 < q) (hw : 0 ≤ w) :
    0 ≤ q*w^2 - 2*p*g*w := by
  have h' : (2:ℝ)*p*g*w ≤ 0 := by
    rw [mul_assoc 2 p g]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) hw
  exact sub_nonneg.mpr (h'.trans (by positivity))

/-- If the means have the same sign, increasing a cannot make an
ineligible inhibitory candidate eligible with all observations fixed.
The statement does not compare later rounds with different residuals. -/
theorem inhibitory_subset {a b c m d v τ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hv : 0 < v) (hd : 0 ≤ m*d) (ht : 0 ≤ τ)
    (h : τ < score (-1) (evidence b c m d) (energy b v m)) :
    τ < score (-1) (evidence a c m d) (energy a v m) := by
  have hb := ha.trans hab
  have qa : 0 < energy a v m := by unfold energy; positivity
  have qb : 0 < energy b v m := by unfold energy; positivity
  have hq : energy a v m ≤ energy b v m :=
    add_le_add_right (mul_le_mul_of_nonneg_right hab (sq_nonneg m)) _
  have hg : evidence a c m d ≤ evidence b c m d := by
    unfold evidence
    rw [mul_assoc a, mul_assoc b]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hab hd) _
  unfold score at *
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr qb)] at h
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr qa)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) ht)
    (lt_of_lt_of_le h (by linarith))

/-- A raw contribution δ times a chosen activity with mean u and
cross-covariance h modifies both terms at the next candidate. -/
theorem next_evidence (a c m d δ h u : ℝ) :
    evidence a (c - δ*h) m (d - δ*u) =
      evidence a c m d - δ*(h + a*m*u) := by
  unfold evidence
  ring

/-- Two nonnegative, paired observations pass from inhibition to a tie
and then excitation. The middle evidence is exactly zero. -/
theorem two_samples :
    let w := collect [(0,9), (1,7)]
    evidence (1/16) (w.co/2) w.mx w.my = -1/4 ∧
    evidence (1/8) (w.co/2) w.mx w.my = 0 ∧
    evidence (1/4) (w.co/2) w.mx w.my = 1/2 := by
  norm_num [evidence, collect, empty, add]

end
end NERVA.Development.RecruitmentLevel
