import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! H111. Discrete laws, equal priors, no conditioning on a key being sent.
Two bounds for fixed independent Poisson channels or intervals, with all
counts on ℕ included. This complements CheckVisualAffinity with explicit
total variation and common-mass bounds. The hypotheses do not follow from
a single PRNG trace. A receiver must have no other information about the
hypothesis once the observation is given. -/
namespace Research.TerminalBound
open Real
open scoped NNReal
noncomputable section

variable {X Y : Type} {p q : X → ℝ}

def halfDiff (p q : X → ℝ) (x : X) := |p x - q x| / 2
def tv (p q : X → ℝ) := ∑' x, halfDiff p q x
def overlap (p q : X → ℝ) (x : X) := √(p x) * √(q x)

private theorem tv_sum (ps : HasSum p 1) (qs : HasSum q 1) :
    HasSum (halfDiff p q) (tv p q) := ((ps.sub qs).summable.abs.div_const 2).hasSum

private theorem average (ps : HasSum p 1) (qs : HasSum q 1) :
    HasSum (fun x => (p x + q x)/2) 1 := by
  convert (ps.add qs).div_const 2 using 1
  norm_num

/-- Two-dimensional Cauchy–Schwarz. The vector with components
|p-q|/2 and √p√q has length (p+q)/2 at each outcome. -/
private theorem point (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    u*(|a-b|/2) + v*(√a*√b) ≤ √(u^2+v^2)*((a+b)/2) := by
  have circle : (|a-b|/2)^2 + (√a*√b)^2 = ((a+b)/2)^2 := by
    rw [div_pow, sq_abs, mul_pow, sq_sqrt ha, sq_sqrt hb]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), ← circle]
  nlinarith only [sq_nonneg (u*(√a*√b) - v*(|a-b|/2))]

theorem tv_hellinger (hp : 0 ≤ p) (hq : 0 ≤ q) (ps : HasSum p 1) (qs : HasSum q 1)
    {A : ℝ} (affinity : HasSum (overlap p q) A) :
    tv p q ≤ √(1-A^2) := by
  let u := tv p q
  have le := hasSum_le (fun x => point (p x) (q x) u A (hp x) (hq x))
    (((tv_sum ps qs).mul_left u).add (affinity.mul_left A))
    ((average ps qs).mul_left (√(u^2+A^2)))
  have value : u^2 + A^2 ≤ √(u^2+A^2) := by simpa [u, sq] using le
  have eq := sq_sqrt (show 0 ≤ u^2+A^2 by positivity)
  apply le_sqrt_of_sq_le
  change u^2 ≤ _
  nlinarith only [eq, value, sq_nonneg (√(u^2+A^2) - 1)]

/-- A common subdistribution of mass M implies TV ≤ 1-M. -/
theorem tv_common (ps : HasSum p 1) (qs : HasSum q 1)
    {r : X → ℝ} {M : ℝ} (left : r ≤ p) (right : r ≤ q) (mass : HasSum r M) :
    tv p q ≤ 1-M := by
  refine hasSum_le ?_ (tv_sum ps qs) ((average ps qs).sub mass)
  intro x
  change |p x - q x| / 2 ≤ (p x + q x) / 2 - r x
  have a : r x ≤ p x := left x
  have b : r x ≤ q x := right x
  rcases le_total (p x) (q x) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

/-- Conditional probabilities of two distinct guesses. The remaining
probability includes abstentions and every other output. -/
def success (p q a b : X → ℝ) := ∑' x, (p x * a x + q x * b x)/2

theorem decision (hp : 0 ≤ p) (hq : 0 ≤ q) (ps : HasSum p 1) (qs : HasSum q 1)
    (a b : X → ℝ) (votes : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ a x+b x ≤ 1) :
    success p q a b ≤ (1+tv p q)/2 := by
  have dom (x : X) :
      (p x*a x + q x*b x)/2 ≤ ((p x+q x)/2 + halfDiff p q x)/2 := by
    obtain ⟨ha,hb,h⟩ := votes x
    unfold halfDiff
    rcases le_total (p x) (q x) with lt | lt
    · rw [abs_of_nonpos (sub_nonpos.mpr lt)]
      linarith [mul_le_mul_of_nonneg_right lt ha, mul_le_mul_of_nonneg_left h (hq x)]
    · rw [abs_of_nonneg (sub_nonneg.mpr lt)]
      linarith [mul_le_mul_of_nonneg_right lt hb, mul_le_mul_of_nonneg_left h (hp x)]
  have sum := ((average ps qs).add (tv_sum ps qs)).div_const 2
  have nn (x : X) : 0 ≤ (p x*a x + q x*b x)/2 :=
    div_nonneg (add_nonneg (mul_nonneg (hp x) (votes x).1)
      (mul_nonneg (hq x) (votes x).2.1)) (by norm_num)
  exact hasSum_le dom (Summable.of_nonneg_of_le nn dom sum.summable).hasSum sum

structure Pair (p q : X → ℝ) (D E : ℝ) : Prop where
  left : 0 ≤ p
  right : 0 ≤ q
  sumLeft : HasSum p 1
  sumRight : HasSum q 1
  affinity : HasSum (overlap p q) (exp (-D/2))
  common : ∃ r : X → ℝ, 0 ≤ r ∧ r ≤ p ∧ r ≤ q ∧ HasSum r (exp (-E))

variable {D E : ℝ}

theorem Pair.variation (h : Pair p q D E) :
    tv p q ≤ min (√(1-exp (-D))) (1-exp (-E)) := by
  have le := tv_hellinger h.left h.right h.sumLeft h.sumRight h.affinity
  rw [sq, ← exp_add, show -D/2 + -D/2 = -D by ring] at le
  obtain ⟨_,_,a,b,m⟩ := h.common
  exact le_min le (tv_common h.sumLeft h.sumRight a b m)

theorem Pair.randomized (h : Pair p q D E) (a b : X → ℝ)
    (votes : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ a x+b x ≤ 1) :
    success p q a b ≤ (1 + min (√(1-exp (-D))) (1-exp (-E)))/2 := by
  apply le_trans (decision h.left h.right h.sumLeft h.sumRight a b votes)
  linarith [h.variation]

/-- Any deterministic processing followed by a fixed binary decision.
All downstream state supplied to receive must be common to both cases. -/
theorem Pair.bound (h : Pair p q D E) (receive : X → Y) (read : Y → Option Bool) :
    success p q (fun x => if read (receive x) = some false then 1 else 0)
      (fun x => if read (receive x) = some true then 1 else 0) ≤
      (1 + min (√(1-exp (-D))) (1-exp (-E)))/2 := by
  apply h.randomized
  intro x
  rcases read (receive x) with _ | (_ | _) <;> norm_num

def independent (p : X → ℝ) (r : Y → ℝ) (x : X × Y) := p x.1 * r x.2

private theorem product_sum {p : X → ℝ} {r : Y → ℝ} {a b : ℝ} (hn : 0 ≤ p) (hm : 0 ≤ r)
    (hp : HasSum p a) (hr : HasSum r b) : HasSum (independent p r) (a*b) :=
  hp.mul hr (hp.summable.mul_of_nonneg hr.summable hn hm)

/-- Both exponents add for independent channels or fixed independent
time intervals. No assumption of independence between decisions. -/
theorem Pair.product {r s : Y → ℝ} {F G : ℝ} (a : Pair p q D E) (b : Pair r s F G) :
    Pair (independent p r) (independent q s) (D+F) (E+G) := by
  refine ⟨fun z => mul_nonneg (a.left z.1) (b.left z.2),
    fun z => mul_nonneg (a.right z.1) (b.right z.2), ?_, ?_, ?_, ?_⟩
  · simpa using product_sum a.left b.left a.sumLeft b.sumLeft
  · simpa using product_sum a.right b.right a.sumRight b.sumRight
  · rw [show -(D+F)/2 = -D/2 + -F/2 by ring, exp_add]
    refine (product_sum (fun _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (fun _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) a.affinity b.affinity).congr_fun ?_
    intro z
    simp only [overlap, independent, sqrt_mul (a.left z.1), sqrt_mul (a.right z.1)]
    ring
  · obtain ⟨u,hu,up,uq,us⟩ := a.common
    obtain ⟨v,hv,vr,vs,vt⟩ := b.common
    rw [neg_add, exp_add]
    exact ⟨independent u v, fun z => mul_nonneg (hu z.1) (hv z.2),
      fun z => mul_le_mul (up z.1) (vr z.2) (hv z.2) (a.left z.1),
      fun z => mul_le_mul (uq z.1) (vs z.2) (hv z.2) (a.right z.1),
      product_sum hu hv us vt⟩

/-- Two-parameter mass. Equal parameters give the Poisson law.
Arithmetic and geometric means give its affinity series. Maximum and
minimum give a pointwise lower envelope common to the two laws. -/
def mass (a b : ℝ) (k : ℕ) := exp (-a) * b^k / k.factorial
def poisson (a : ℝ≥0) := mass a a

theorem mass_sum (a b : ℝ) : HasSum (mass a b) (exp (-a+b)) := by
  have series := (NormedSpace.expSeries_div_hasSum_exp b).mul_left (exp (-a))
  rw [← exp_eq_exp_ℝ, ← exp_add] at series
  exact series.congr_fun fun k => mul_div_assoc _ _ _

private theorem common_le (a b u : ℝ) (low : 0 ≤ b) (high : u ≤ a) (small : b ≤ u) :
    mass a b ≤ mass u u := by
  intro k
  unfold mass
  exact div_le_div_of_nonneg_right
    (mul_le_mul (exp_le_exp.mpr (neg_le_neg high)) (pow_le_pow_left₀ low small k)
      (pow_nonneg low _) (exp_pos _).le) (by positivity)

/-- Independent ideal count laws on all natural numbers, zero rates included. -/
theorem poisson_pair (a b : ℝ≥0) :
    Pair (poisson a) (poisson b) ((√a-√b)^2) |(a : ℝ)-b| := by
  have na := NNReal.zero_le_coe (q := a)
  have nb := NNReal.zero_le_coe (q := b)
  refine ⟨fun k => by change 0 ≤ mass a a k; unfold mass; positivity,
    fun k => by change 0 ≤ mass b b k; unfold mass; positivity,
    ProbabilityTheory.hasSum_one_poissonMeasure a, ProbabilityTheory.hasSum_one_poissonMeasure b, ?_, ?_⟩
  · have series := mass_sum (((a : ℝ)+b)/2) (√a*√b)
    rw [show -(((a : ℝ)+b)/2)+√a*√b = -((√a-√b)^2)/2 by
      rw [sub_sq, sq_sqrt na, sq_sqrt nb]
      ring] at series
    refine series.congr_fun fun k => ?_
    unfold overlap poisson mass
    rw [← sqrt_mul (by positivity), sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    rw [div_pow, mul_pow, pow_two (exp _), ← exp_add,
      show -(((a : ℝ)+b)/2) + -(((a : ℝ)+b)/2) = -(a : ℝ) + -b by ring, exp_add,
      ← pow_mul, Nat.mul_comm k 2, pow_mul, mul_pow, sq_sqrt na, sq_sqrt nb, mul_pow]
    ring
  · have low := le_min na nb
    refine ⟨mass (max (a : ℝ) b) (min (a : ℝ) b), fun k => ?_,
      common_le _ _ _ low (le_max_left _ _) (min_le_left _ _),
      common_le _ _ _ low (le_max_right _ _) (min_le_right _ _), ?_⟩
    · change 0 ≤ mass _ _ k
      unfold mass
      positivity
    · have eq : -|(a : ℝ)-b| = -(max (a : ℝ) b)+min (a : ℝ) b := by
        rcases le_total (a : ℝ) b with h | h
        · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
          ring
        · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
          ring
      rw [eq]
      exact mass_sum _ _

/-- A fixed observation interval of duration t at respective rates a,b. -/
theorem segment (a b t : ℝ≥0) :
    Pair (poisson (a*t)) (poisson (b*t)) ((√a-√b)^2 * t) (|(a : ℝ)-b| * t) := by
  have law := poisson_pair (a*t) (b*t)
  rw [NNReal.coe_mul, NNReal.coe_mul, sqrt_mul NNReal.zero_le_coe, sqrt_mul NNReal.zero_le_coe,
      ← sub_mul, mul_pow, sq_sqrt NNReal.zero_le_coe, ← sub_mul, abs_mul,
      abs_of_nonneg NNReal.zero_le_coe] at law
  exact law

end
end Research.TerminalBound
