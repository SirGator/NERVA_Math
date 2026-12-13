import Research.Model.FastMemory

/-! Local statements about two answer alternatives. Conditional masses are
rational and non-negative in the interpretation. Only the finite decision
error below is about rounding. No assumption of calibrated text similarity. -/
namespace Research.EditMemory

def chain (s : ℕ) : ℕ → Bool × ℕ
  | 0 => (false,0)
  | n+1 =>
    let previous := chain s n
    if previous.1 || decide (s ≤ previous.2+1) then (true,0) else (false,previous.2+1)

/-- The native gate first receives its bias and stored count, then a unit pulse. -/
theorem threshold (s r : ℕ) (cap : s ≤ 64) (short : r < s) :
    64-s+r < 64 ∧ (64 ≤ 64-s+r+1 ↔ s ≤ r+1) := by omega

/-- At fixed protection a run of observations of one rival has an
exact switching time. The entry begins without a pending rival. -/
theorem run_length (s n : ℕ) (hs : 0 < s) :
    chain s n = if s ≤ n then (true,0) else (false,n) := by
  induction n with
  | zero => simp [chain, Nat.not_le.mpr hs]
  | succ n ih =>
    rw [chain, ih]
    by_cases h : s ≤ n
    · simp [h, show s ≤ n+1 by omega]
    · by_cases j : s ≤ n+1 <;> simp [h,j]

/-- At the first contradiction the same decision cannot both retain
the old answer and switch to its distinct replacement. -/
theorem ambiguous {α : Type} (a b chosen : α) (h : a ≠ b) :
    chosen ≠ a ∨ chosen ≠ b := by
  by_cases e : chosen = a
  · exact Or.inr (e.symm ▸ h)
  · exact Or.inl e

def prior (p a b : ℚ) : ℚ := (1-p)*a+p*b

theorem conservation (p a b : ℚ) :
    prior p a b + prior p b a = a+b := by unfold prior; ring

theorem contrast (p a b : ℚ) :
    prior p b a - prior p a b = (1-2*p)*(b-a) := by unfold prior; ring

theorem predict_nonnegative (p a b : ℚ) (hp : 0 ≤ p ∧ p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ prior p a b := by
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) ha) (mul_nonneg hp.1 hb)

/-- For an observation of B, its predicted mass must reach the observation
error times the total mass in order for its posterior to match or exceed A. -/
theorem flip_criterion (p q a b : ℚ) :
    q * prior p a b ≤ (1-q) * prior p b a ↔ q*(a+b) ≤ prior p b a := by
  rw [← conservation p a b]
  constructor <;> intro h <;> linarith

theorem sufficient_switch (p q a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (low : q ≤ p) (stable : p ≤ 1/2) :
    q * prior p a b ≤ (1-q) * prior p b a := by
  apply (flip_criterion p q a b).mpr
  unfold prior
  nlinarith [mul_nonneg (sub_nonneg.mpr low) ha,
             mul_nonneg (show 0 ≤ 1-p-q by linarith) hb]

/-- The expected correct mass, summed over the two observations.
A decision with access to the true predictive masses cannot do worse
in expectation than always copying the latest observation. -/
def correctMass (p q a b : ℚ) : ℚ :=
  max ((1-q)*prior p a b) (q*prior p b a) +
  max (q*prior p a b) ((1-q)*prior p b a)

theorem copy_bound (p q a b : ℚ) :
    (1-q)*(a+b) ≤ correctMass p q a b := by
  rw [← conservation p a b, mul_add]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem strict_gain (p q a b : ℚ) (h : prior p b a < q*(a+b)) :
    (1-q)*(a+b) < correctMass p q a b := by
  have tight : (1-q)*prior p b a < q*prior p a b :=
    lt_of_not_ge (fun e => not_le.mpr h ((flip_criterion p q a b).mp e))
  rw [← conservation p a b, mul_add]
  exact add_lt_add_of_le_of_lt (le_max_left _ _) (tight.trans_le (le_max_left _ _))
/-- If the left side has accumulated probability A and the right side B,
the difference of the rounded signed inputs controls excess error for
either tie convention. -/
theorem sum_error {ι : Type} (s : Finset ι) (truth approx : ι → ℚ) (eps : ℚ)
    (bounds : ∀ i ∈ s, truth i - approx i ≤ eps ∧ approx i - truth i ≤ eps) :
    (∑ i ∈ s, truth i) - (∑ i ∈ s, approx i) ≤ s.card*eps ∧
    (∑ i ∈ s, approx i) - (∑ i ∈ s, truth i) ≤ s.card*eps := by
  have one (a b : ι → ℚ) (h : ∀ i ∈ s, a i - b i ≤ eps) :
      (∑ i ∈ s, a i) - (∑ i ∈ s, b i) ≤ s.card*eps := by
    rw [← Finset.sum_sub_distrib]
    simpa using (Finset.sum_le_sum h)
  exact ⟨one truth approx fun i hi => (bounds i hi).1,
         one approx truth fun i hi => (bounds i hi).2⟩

theorem finite_choice {ι : Type} (s : Finset ι) (truth approx : ι → ℚ)
    (count : s.card = 20)
    (bounds : ∀ i ∈ s, truth i - approx i ≤ 1/2097152 ∧ approx i - truth i ≤ 1/2097152)
    (a b chosen : ℚ) (score : (∑ i ∈ s, truth i) = b-a)
    (rule : ((∑ i ∈ s, approx i) ≤ 0 ∧ chosen = a) ∨
            (0 ≤ (∑ i ∈ s, approx i) ∧ chosen = b)) :
    max a b - chosen ≤ 10/1048576 := by
  obtain ⟨l,r⟩ := sum_error s truth approx _ bounds
  rw [count,score] at l r
  norm_num at l r
  apply sub_le_iff_le_add.mpr
  rcases rule with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> apply max_le <;> linarith

/-- Two observation channels can have the same one-step disagreement
rate. The parameter pair is not identified by that rate alone. -/
def disagreement (p q : ℚ) : ℚ :=
  p*((1-q)^2+q^2) + (1-p)*2*q*(1-q)

theorem one_lag_ambiguous :
    disagreement (3/8) 0 = disagreement 0 (1/4) ∧
    (3/8 : ℚ) ≠ 0 ∧ (0 : ℚ) ≠ 1/4 := by
  norm_num [disagreement]

/-- With two exact positive lag correlations the persistence parameter
is identifiable. Sampling noise and drifting rates are outside the claim. -/
theorem two_lags (p q first second : ℚ)
    (h1 : first = (1-2*p)*(1-2*q)^2)
    (h2 : second = (1-2*p)^2*(1-2*q)^2) (pos : first ≠ 0) :
    (1-second/first)/2 = p := by
  have h : second = (1-2*p)*first := by rw [h1,h2]; ring
  field_simp
  rw [h]
  ring

/-- Transfer a share of the mass of one answer to each of twenty
reliability hypotheses, without transferring any to the other answer. -/
def renew (h total x : ℚ) : ℚ := (1-h)*x+h*(total/20)

theorem marginal {ι : Type} (s : Finset ι) (x : ι → ℚ) (h : ℚ)
    (count : s.card = 20) :
    (∑ i ∈ s, renew h (∑ j ∈ s, x j) (x i)) = ∑ i ∈ s, x i := by
  simp only [renew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    count, nsmul_eq_mul]
  norm_num
  ring

theorem contraction (h total x y : ℚ) :
    renew h total x - renew h total y = (1-h)*(x-y) := by
  unfold renew
  ring

theorem recover_prior (a b x y : ℚ) (sum : a+b = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1/1280 ≤ renew (1/64) a x + renew (1/64) b y := by
  unfold renew
  linarith

/-- Every hypothesis recovers positive probability after either symbol.
The denominator z is the total predictive probability of the observation. -/
theorem recover_posterior (p q a b z : ℚ)
    (hp : 1/128 ≤ p ∧ p ≤ 1/2) (hq : 0 ≤ q ∧ q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (mass : 1/1280 ≤ a+b) (hz : 0 < z ∧ z ≤ 1) :
    1/163840 ≤ (q*prior p a b + (1-q)*prior p b a)/z := by
  have lower (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (m : 1/1280 ≤ x+y) :
      1/163840 ≤ prior p x y := by
    unfold prior
    linarith [mul_nonneg (show 0 ≤ 1-p-1/128 by linarith) hx,
              mul_nonneg (sub_nonneg.mpr hp.1) hy]
  apply (le_div_iff₀ hz.1).mpr
  linarith [mul_le_mul_of_nonneg_left (lower a b ha hb mass) hq.1,
    mul_le_mul_of_nonneg_left (lower b a hb ha (by linarith)) (sub_nonneg.mpr hq.2)]

/-- Each triple contains the probabilities assigned by the three banks
to the next observed symbol, conditional on the preceding observations. -/
abbrev Triple := ℚ × ℚ × ℚ

def total3 (w : Triple) : ℚ := w.1+w.2.1+w.2.2
def weigh (w p : Triple) : Triple := (w.1*p.1, w.2.1*p.2.1, w.2.2*p.2.2)

def accumulate (w : Triple) : List Triple → Triple
  | [] => w
  | p :: rest => accumulate (weigh w p) rest

def forecast (w : Triple) : List Triple → ℚ
  | [] => 1
  | p :: rest => (total3 (weigh w p) / total3 w) * forecast (weigh w p) rest

def valid3 (w : Triple) : Prop := 0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2

theorem positive_update {w p : Triple} (hw : valid3 w) (hp : valid3 p) :
    valid3 (weigh w p) :=
  ⟨mul_pos hw.1 hp.1, mul_pos hw.2.1 hp.2.1, mul_pos hw.2.2 hp.2.2⟩

theorem telescope (w : Triple) (ps : List Triple) (hw : valid3 w)
    (hp : ∀ p ∈ ps, valid3 p) :
    forecast w ps * total3 w = total3 (accumulate w ps) ∧ valid3 (accumulate w ps) := by
  induction ps generalizing w with
  | nil => exact ⟨by simp [forecast, accumulate], hw⟩
  | cons p ps ih =>
    have hn : total3 w ≠ 0 := ne_of_gt (add_pos (add_pos hw.1 hw.2.1) hw.2.2)
    have step := ih (weigh w p) (positive_update hw (hp p (by simp)))
      (fun a ha => hp a (by simp [ha]))
    refine ⟨?_, step.2⟩
    rw [forecast, accumulate, ← step.1]
    field_simp

/-- For a uniform initial mixture the likelihood of an entire observation
sequence dominates one third of each individual sequence likelihood. -/
theorem sequence_bound (ps : List Triple) (hp : ∀ p ∈ ps, valid3 p) :
    let w := accumulate (1,1,1) ps
    max w.1 (max w.2.1 w.2.2) / 3 ≤ forecast (1,1,1) ps := by
  have h := telescope (1,1,1) ps (by norm_num [valid3]) hp
  dsimp only
  apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 3)).mpr
  have e := h.1
  have a := h.2
  unfold total3 at e
  unfold valid3 at a
  refine max_le ?_ (max_le ?_ ?_) <;> linarith

/-- Rank-one recursive least squares. For each coordinate i assume
    (A w)i = b and (A P x)i = xi. Put t = xᵀ w and v = xᵀ P x.
    The new normal equation holds after adding x xᵀ and x y. -/
theorem online_normal (b xi y t v : ℚ) (hd : 0 < 1+v) :
    let e := (y-t)/(1+v)
    b + xi*e + xi*(t+v*e) = b + xi*y := by
  dsimp only
  have hn := ne_of_gt hd
  field_simp
  ring

/-- In the same notation, given A P = I, the new inverse still has
    product I. Here entry is the (i,j) entry of I and uj = (xᵀ P)j. -/
theorem online_inverse (entry xi uj v : ℚ) (hd : 0 < 1+v) :
    entry - xi*uj/(1+v) + xi*(uj-v*uj/(1+v)) = entry := by
  have hn := ne_of_gt hd
  field_simp
  ring

/-- Inputs have magnitude at most one. Round each scaled weight
to the nearest integer and compare at the same scaled threshold. -/
theorem online_readout {ι : Type} (s : Finset ι) (truth approx : ι → ℚ)
    (count : s.card = 34)
    (bounds : ∀ i ∈ s, truth i - approx i ≤ 1/2 ∧ approx i - truth i ≤ 1/2)
    (cut : ℚ) (gap : (∑ i ∈ s, truth i) + 17 < cut ∨ cut + 17 ≤ ∑ i ∈ s, truth i) :
    (cut ≤ ∑ i ∈ s, approx i) ↔ (cut ≤ ∑ i ∈ s, truth i) := by
  have h := sum_error s truth approx (1/2) bounds
  rw [count] at h
  norm_num at h
  rcases gap with small | large <;> constructor <;> intro ht <;> linarith

end Research.EditMemory
