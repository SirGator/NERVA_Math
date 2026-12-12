import Mathlib

/-!
Two equally likely screen conditions, one fixed readout with no other input.
The outcome may include all count channels up to a predeclared release. A
silence (or any other key) earns zero. All trials stay in the denominator.

The finite Cauchy–Schwarz step does not truncate a Poisson variable. We
pass to convergent sums, then compute the affinity of counts on ℕ exactly.
Products assume independent observations *conditional on the screen*.
They describe fixed rate histories, not feedback selected through earlier
samples or the performance of particular paired, seeded replays. The
readout may use additional randomness only if the conditional decision
law given counts is the same under both hypotheses. We do not verify
that assumption for actual spike timestamps, the numerical encoder,
integration endpoints or the absence of background cues.
-/
namespace Research.VisualAffinity
open Real Filter
open scoped NNReal
noncomputable section
variable {X Y : Type}

/-- The two conditional success masses added before applying the prior. -/
def credit (p q : ℝ) : Option Bool → ℝ
  | none => 0
  | some false => p
  | some true => q

def success (p q : X → ℝ) (read : X → Option Bool) :=
  (∑' x, credit (p x) (q x) (read x)) / 2

def overlap (p q : X → ℝ) (x : X) := √(p x) * √(q x)

/-- Apply Cauchy–Schwarz to the absolute difference and the sum of
square-root masses. No normalization is needed on partial sums. -/
theorem finite_step (s : Finset X) (p q : X → ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (read : X → Option Bool) :
    2 * (∑ x ∈ s, credit (p x) (q x) (read x)) ≤
      (∑ x ∈ s, (p x + q x)) +
      √((∑ x ∈ s, (p x + q x - 2 * overlap p q x)) *
        ∑ x ∈ s, (p x + q x + 2 * overlap p q x)) := by
  let f x := |√(p x) - √(q x)|
  let g x := √(p x) + √(q x)
  have minus (x : X) : f x ^ 2 = p x + q x - 2 * overlap p q x := by
    unfold f overlap
    rw [sq_abs, sub_sq, sq_sqrt (hp x), sq_sqrt (hq x)]
    ring
  have plus (x : X) : g x ^ 2 = p x + q x + 2 * overlap p q x := by
    unfold g overlap
    rw [add_sq, sq_sqrt (hp x), sq_sqrt (hq x)]
    ring
  have cs := le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s f g)
  simp_rw [minus, plus] at cs
  apply le_trans _ (add_le_add_right cs _)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have diff : f x * g x = |p x - q x| := by
    have nonneg : 0 ≤ g x := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    change |√(p x) - √(q x)| * g x = _
    rw [← abs_of_nonneg nonneg, ← abs_mul]
    unfold g
    rw [show (√(p x) - √(q x)) * (√(p x) + √(q x)) =
        √(p x) ^ 2 - √(q x) ^ 2 by ring, sq_sqrt (hp x), sq_sqrt (hq x)]
  rw [diff]
  have px : 0 ≤ p x := hp x
  have qx : 0 ≤ q x := hq x
  cases read x with
  | none => simp only [credit]; linarith [abs_nonneg (p x - q x)]
  | some k =>
    cases k <;> simp only [credit] <;>
      linarith [le_abs_self (p x - q x), neg_le_abs (p x - q x)]

/-- Equal-prior bound on the unconditional success probability. Includes
finite outcome spaces and countable ones with convergent mass functions. -/
theorem decision {p q : X → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ps : HasSum p 1) (qs : HasSum q 1) {A : ℝ} (affinity : HasSum (overlap p q) A)
    (read : X → Option Bool) :
    success p q read ≤ (1 + √(1 - A ^ 2)) / 2 := by
  have total : HasSum (fun x => p x + q x) 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact ps.add qs
  have reward : Summable (fun x => credit (p x) (q x) (read x)) := by
    apply Summable.of_nonneg_of_le _ _ total.summable
    all_goals
      intro x
      have px : 0 ≤ p x := hp x
      have qx : 0 ≤ q x := hq x
      rcases read x with _ | (_ | _) <;> simp [credit, px, qx, add_nonneg px qx]
  have lo := total.sub (affinity.mul_left 2)
  have hi := total.add (affinity.mul_left 2)
  have h := le_of_tendsto_of_tendsto' (Tendsto.const_mul 2 reward.hasSum)
    (Tendsto.add total (Tendsto.sqrt (Tendsto.mul lo hi)))
    (fun s => finite_step s p q hp hq read)
  rw [show (2 - 2 * A) * (2 + 2 * A) = 2 ^ 2 * (1 - A ^ 2) by ring,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  unfold success
  linarith

/-- D is minus twice the logarithm of affinity for these laws. -/
structure Pair (p q : X → ℝ) (D : ℝ) : Prop where
  left : 0 ≤ p
  right : 0 ≤ q
  sumLeft : HasSum p 1
  sumRight : HasSum q 1
  affinity : HasSum (overlap p q) (exp (-D / 2))

theorem Pair.bound {p q : X → ℝ} {D : ℝ} (h : Pair p q D) (read : X → Option Bool) :
    success p q read ≤ (1 + √(1 - exp (-D))) / 2 := by
  have le := decision h.left h.right h.sumLeft h.sumRight h.affinity read
  rwa [sq, ← exp_add, show -D / 2 + -D / 2 = -D by ring] at le

/-- Extra randomness, including any timing cues, is allowed **if** at
each count vector x the same two decision probabilities apply under both
hypotheses. The residual probability is silence or other keys. -/
theorem Pair.randomized {p q : X → ℝ} {D : ℝ} (h : Pair p q D) (a b : X → ℝ)
    (votes : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ a x + b x ≤ 1) :
    (∑' x, (p x * a x + q x * b x)) / 2 ≤ (1 + √(1 - exp (-D))) / 2 := by
  let best x := if p x < q x then some true else some false
  let score x := credit (p x) (q x) (best x)
  have dominates (x) : p x * a x + q x * b x ≤ score x := by
    obtain ⟨u, v, w⟩ := votes x
    have px : 0 ≤ p x := h.left x
    have qx : 0 ≤ q x := h.right x
    unfold score best
    split
    · rename_i less
      change _ ≤ q x
      nlinarith [mul_le_mul_of_nonneg_left w qx]
    · rename_i less
      change _ ≤ p x
      nlinarith [mul_le_mul_of_nonneg_left w px]
  have nn (x) : 0 ≤ p x * a x + q x * b x :=
    add_nonneg (mul_nonneg (h.left x) (votes x).1) (mul_nonneg (h.right x) (votes x).2.1)
  have summable : Summable score := by
    apply Summable.of_nonneg_of_le (fun x => (nn x).trans (dominates x)) _
      (h.sumLeft.add h.sumRight).summable
    intro x
    unfold score best
    split
    · exact le_add_of_nonneg_left (h.left x)
    · exact le_add_of_nonneg_right (h.right x)
  apply le_trans _ (h.bound best)
  exact div_le_div_of_nonneg_right
    ((Summable.of_nonneg_of_le nn dominates summable).tsum_le_tsum dominates summable)
    (by norm_num)

def independent (p : X → ℝ) (r : Y → ℝ) (z : X × Y) := p z.1 * r z.2

private theorem product_sum {p : X → ℝ} {r : Y → ℝ} {a b : ℝ} (hn : 0 ≤ p) (hm : 0 ≤ r)
    (hp : HasSum p a) (hr : HasSum r b) : HasSum (independent p r) (a * b) :=
  hp.mul hr (hp.summable.mul_of_nonneg hr.summable hn hm)

/-- Affinities multiply, so D adds over independent channels or windows. -/
theorem Pair.product {p q : X → ℝ} {r s : Y → ℝ} {D E : ℝ}
    (a : Pair p q D) (b : Pair r s E) :
    Pair (independent p r) (independent q s) (D + E) := by
  refine ⟨fun z => mul_nonneg (a.left z.1) (b.left z.2),
    fun z => mul_nonneg (a.right z.1) (b.right z.2), ?_, ?_, ?_⟩
  · simpa using product_sum a.left b.left a.sumLeft b.sumLeft
  · simpa using product_sum a.right b.right a.sumRight b.sumRight
  · rw [show -(D + E) / 2 = -D / 2 + -E / 2 by ring, exp_add]
    refine (product_sum (fun _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (fun _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) a.affinity b.affinity).congr_fun ?_
    intro z
    simp only [overlap, independent, sqrt_mul (a.left z.1), sqrt_mul (a.right z.1)]
    ring

def poisson (m : ℝ≥0) (k : ℕ) : ℝ := exp (-m : ℝ) * (m : ℝ) ^ k / k.factorial

/-- One interval with means a and b. The infinite series includes zero
means, arbitrarily many arrivals and the zero-arrival observation. -/
theorem poisson_pair (a b : ℝ≥0) : Pair (poisson a) (poisson b) ((√a - √b) ^ 2) := by
  refine ⟨fun k => by change 0 ≤ poisson a k; unfold poisson; positivity,
    fun k => by change 0 ≤ poisson b k; unfold poisson; positivity,
    ProbabilityTheory.hasSum_one_poissonMeasure a, ProbabilityTheory.hasSum_one_poissonMeasure b, ?_⟩
  have series := (NormedSpace.expSeries_div_hasSum_exp (√a * √b)).mul_left
    (exp ((-(a : ℝ) - b) / 2))
  rw [← exp_eq_exp_ℝ, ← exp_add, show (-(a : ℝ) - b) / 2 + √a * √b =
    -((√a - √b) ^ 2) / 2 by
      rw [sub_sq, sq_sqrt (NNReal.zero_le_coe (q := a)),
          sq_sqrt (NNReal.zero_le_coe (q := b))]
      ring] at series
  refine series.congr_fun fun k => ?_
  unfold overlap poisson
  rw [← sqrt_mul (by positivity), sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  rw [mul_pow, pow_two (exp _), ← exp_add, show (-(a : ℝ) - b) / 2 + (-(a : ℝ) - b) / 2 =
    -(a : ℝ) + -b by ring, exp_add, div_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul,
    mul_pow, sq_sqrt (NNReal.zero_le_coe (q := a)),
    sq_sqrt (NNReal.zero_le_coe (q := b)), mul_pow]
  ring

/-- For a fixed duration in seconds, a count has mean rate × duration.
This recovers the term accumulated by delay_pixels.prefix_bounds. -/
theorem segment (a b duration : ℝ≥0) :
    Pair (poisson (a * duration)) (poisson (b * duration))
      ((√a - √b) ^ 2 * duration) := by
  have P := poisson_pair (a * duration) (b * duration)
  rw [NNReal.coe_mul, NNReal.coe_mul, sqrt_mul NNReal.zero_le_coe,
    sqrt_mul NNReal.zero_le_coe, ← sub_mul, mul_pow, sq_sqrt NNReal.zero_le_coe] at P
  exact P

/-- Two fixed intervals, possibly with different rates and durations.
Repeated application of product covers any fixed finite sequence. -/
example (a b c d t u : ℝ≥0) (read : ℕ × ℕ → Option Bool) :
    success (independent (poisson (a*t)) (poisson (c*u)))
      (independent (poisson (b*t)) (poisson (d*u))) read ≤
        (1 + √(1 - exp (-((√a - √b) ^ 2 * t + (√c - √d) ^ 2 * u)))) / 2 :=
  ((segment a b t).product (segment c d u)).bound read

/-- No contrast gives an upper bound of a half, not a guarantee of it.
Conditioning on emitting a key would change the experiment. -/
example (a : ℝ≥0) (read : ℕ → Option Bool) :
    success (poisson a) (poisson a) read ≤ 1 / 2 ∧
    success (poisson a) (poisson a) (fun _ => none) = 0 := by
  constructor
  · simpa using (poisson_pair a a).bound read
  · simp [success, credit]

end
end Research.VisualAffinity
