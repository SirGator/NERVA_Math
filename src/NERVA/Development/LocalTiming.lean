module

public import NERVA.Development.LocalCircuit
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Response timing in a fixed local linear regime

Fix the released signed input of every afferent, the set of contacts and
the receiver's active linear branch. Assume a constant target and no
weight clipping. With constant comparison signals the centered terms
vanish. Using the most recent response versus the preceding one now gives
two different recurrences even with exactly the same learning rate.

This is a statement about one mode under these hypotheses. It makes no
contraction claim for a changing contact set or the full nonlinear graph.
-/
@[expose] public section

namespace NERVA.Development.LocalTiming
noncomputable section

variable {n : ℕ}

/-- The sign of emission has already been included in each component of s. -/
def residual (s w : Fin n → ℝ) (target : ℝ) : ℝ :=
  (∑ i, s i * w i) - target

def update (s w : Fin n → ℝ) (η ε observed : ℝ) (i : Fin n) : ℝ :=
  w i - η * s i * observed / (s i ^ 2 + ε)

def gain (s : Fin n → ℝ) (η ε : ℝ) : ℝ :=
  η * ∑ i, s i ^ 2 / (s i ^ 2 + ε)

/-- The signed inputs appear squared in the scalar feedback gain. -/
theorem one_step (s w : Fin n → ℝ) (η ε target observed : ℝ) :
    residual s (update s w η ε observed) target =
      residual s w target - gain s η ε * observed := by
  unfold residual gain update
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, sub_right_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gain_bounds (s : Fin n → ℝ) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε) :
    0 ≤ gain s η ε ∧ gain s η ε ≤ η * n := by
  unfold gain
  constructor
  · positivity
  · apply mul_le_mul_of_nonneg_left _ hη
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact (div_le_one (by positivity : 0 < s i ^ 2 + ε)).mpr (by linarith)
      _ = _ := by simp

/-- After 16 contacts, rate 0.05 keeps the upper bound below one
for arbitrary finite signed releases. -/
theorem half_rate (s : Fin 16 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    gain s (1/20) ε ≤ 4/5 := by
  have h := (gain_bounds s (by norm_num : (0:ℝ) ≤ 1/20) hε).2
  norm_num at h
  linarith

/-- A fixed-input example where rate 0.1 crosses one. -/
theorem example_above_one :
    1 < gain (fun _ : Fin 16 => (1:ℝ)) (1/10) (1/100) ∧
        gain (fun _ : Fin 16 => (1:ℝ)) (1/10) (1/100) < 2 := by
  norm_num [gain]

theorem immediate (k x : ℝ) :
    x ^ 2 - (x - k*x) ^ 2 = k * (2-k) * x ^ 2 := by ring

/-- Instantaneous scalar feedback strictly reduces a nonzero squared
residual precisely in the open interval (0,2). -/
theorem immediate_decreases {x : ℝ} (hx : x ≠ 0) (k : ℝ) :
    (x - k*x) ^ 2 < x ^ 2 ↔ 0 < k ∧ k < 2 := by
  rw [← sub_pos, immediate, mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hx)]
  constructor
  · intro h
    by_cases hk : 0 < k
    · exact ⟨hk, by nlinarith⟩
    · exfalso
      nlinarith [sq_nonneg k]
  · rintro ⟨h, u⟩
    exact mul_pos h (by linarith)

/-- A positive definite quadratic form for k > 0. Here x is the current
error and y is the one which determined this weight correction. -/
def energy (k x y : ℝ) : ℝ :=
  2*x^2 + 2*k*(x-y)^2 + k^2*(1+k)*y^2

def dissipation (k : ℝ) : ℝ := k*(1-k)*(2+k)

theorem energy_positive {k x y : ℝ} (hk : 0 < k) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < energy k x y := by
  unfold energy
  rcases h with hx | hy <;> positivity

theorem lagged (k x y : ℝ) :
    energy k x y - energy k (x-k*y) x = dissipation k * (x^2 + y^2) := by
  unfold energy dissipation
  ring

theorem lagged_decreases {k x y : ℝ} (hk : 0 < k) (h : x ≠ 0 ∨ y ≠ 0) :
    energy k (x-k*y) x < energy k x y ↔ k < 1 := by
  have hxy : 0 < x^2+y^2 := by rcases h with hx | hy <;> positivity
  rw [← sub_pos, lagged, mul_pos_iff_of_pos_right hxy]
  unfold dissipation
  rw [mul_pos_iff_of_pos_right (by positivity : 0 < 2+k), mul_pos_iff_of_pos_left hk]
  exact sub_pos

theorem lagged_grows {k x y : ℝ} (hk : 1 < k) (h : x ≠ 0 ∨ y ≠ 0) :
    energy k x y < energy k (x-k*y) x := by
  have hxy : 0 < x^2+y^2 := by rcases h with hx | hy <;> positivity
  rw [← sub_neg, lagged]
  unfold dissipation
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hk)) (by linarith)) hxy

/-- A uniform upper bound for the quadratic form gives a geometric
decrease even for an arbitrary starting pair of consecutive errors. -/
def bound (k : ℝ) : ℝ := 2+4*k+k^2*(1+k)

theorem upper {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) :
    energy k x y ≤ bound k * (x^2 + y^2) := by
  have h : 0 ≤ 2*y^2 + 2*k*(x+y)^2 + k^2*(1+k)*x^2 := by positivity
  unfold energy bound
  linarith only [h]

theorem lagged_contraction {k : ℝ} (hk : 0 < k) (hu : k < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x y, energy k (x-k*y) x ≤ r * energy k x y := by
  have hd : 0 < dissipation k := by
    unfold dissipation
    exact mul_pos (mul_pos hk (sub_pos.mpr hu)) (by linarith)
  have hb : 0 < bound k := by unfold bound; positivity
  have hle : dissipation k ≤ bound k := by
    unfold dissipation bound
    linarith only [show 0 ≤ 2 + 2*k + 2*k^2 + 2*k^3 by positivity]
  refine ⟨1 - dissipation k / bound k, sub_nonneg.mpr ((div_le_one hb).mpr hle),
    sub_lt_self _ (div_pos hd hb), ?_⟩
  intro x y
  have h1 := upper hk.le x y
  have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hd hb).le
  rw [← mul_assoc, div_mul_cancel₀ _ hb.ne'] at h2
  linarith only [h2, lagged k x y]

end
end NERVA.Development.LocalTiming
