import NERVA.Dynamics.Feedback
import Token.Memory.DirectPorts
import Token.Stability.SparseAttention

/-!
# Context pairs at direct output neurons

Two histories produce activity vectors x and y. Exchanging the correct
targets a and b gives a contrast independent of common output preferences.
We characterize when both targets actually win over the whole vocabulary,
and bound their joint softmax confidence using the contrast.
-/

namespace NERVA.Token.ContextPair

open DirectPorts

noncomputable section

variable {V : Type} (x y : V → ℝ) (a b : V)

def contrast : ℝ := (x a - y a) - (x b - y b)

theorem shift (u : V → ℝ) (c d : ℝ) :
    contrast (fun i => x i + u i + c) (fun i => y i + u i + d) a b =
    contrast x y a b := by
  unfold contrast
  ring

/-- The imbalance between the two correct-versus-swapped gaps must
be smaller than the contrast. Each target must also beat all outsiders. -/
theorem winners_iff [Fintype V] [DecidableEq V] (different : a ≠ b) :
    StrictTopK Finset.univ {a} 1 x ∧ StrictTopK Finset.univ {b} 1 y ↔
      |(x a - x b) - (y b - y a)| < contrast x y a b ∧
        ∀ j, j ≠ a → j ≠ b → x j < x a ∧ y j < y b := by
  unfold contrast
  constructor
  · rintro ⟨left, right⟩
    have l (j) (h : j ≠ a) := left.2.2 a (by simp) j (Finset.mem_univ _) (by simpa using h)
    have r (j) (h : j ≠ b) := right.2.2 b (by simp) j (Finset.mem_univ _) (by simpa using h)
    exact ⟨abs_lt.mpr ⟨by linarith [l b different.symm], by linarith [r a different]⟩,
      fun j ha hb => ⟨l j ha, r j hb⟩⟩
  · rintro ⟨h, others⟩
    obtain ⟨p,q⟩ := abs_lt.mp h
    constructor
    · refine ⟨Finset.subset_univ _, by simp, ?_⟩
      intro i hi j _ hj
      rw [Finset.mem_singleton.mp hi]
      by_cases jb : j = b
      · rw [jb]; linarith
      exact (others j (by simpa using hj) jb).1
    · refine ⟨Finset.subset_univ _, by simp, ?_⟩
      intro i hi j _ hj
      rw [Finset.mem_singleton.mp hi]
      by_cases ja : j = a
      · rw [ja]; linarith
      exact (others j ja (by simpa using hj)).2

section

variable [Fintype V]

private theorem rival (T : ℝ) (different : a ≠ b) :
    probability T x a ≤ 1 / (1 + Real.exp ((x b - x a) / T)) := by
  classical
  let z := fun i => x i / T
  have two := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({a, b} : Finset _)) (f := fun i => Real.exp (z i + -z a))
    (fun _ _ _ => Real.exp_nonneg _)
  rw [Finset.sum_pair different, add_neg_cancel, Real.exp_zero] at two
  change maskedSoftmax Finset.univ z a ≤ _
  rw [← maskedSoftmax_shift _ _ (-z a), maskedSoftmax, add_neg_cancel, Real.exp_zero,
    sub_div, sub_eq_add_neg]
  exact one_div_le_one_div_of_le (by positivity) two

/-- Interpreting the measured contrast as confidence is optimistic.
The bound is attained for two opponents with equal correct gaps. -/
theorem joint_bound (T : ℝ) (different : a ≠ b) :
    probability T x a * probability T y b ≤
      1 / (1 + Real.exp (-contrast x y a b / (2*T))) ^ 2 := by
  have l := rival x a b T different
  have r := rival y b a T different.symm
  have nonneg : 0 ≤ probability T y b := maskedSoftmax_nonneg _ _ _
  refine (mul_le_mul l r nonneg (by positivity)).trans ?_
  rw [one_div, one_div, ← mul_inv, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  let u := (x b - x a) / (2*T)
  let v := (y a - y b) / (2*T)
  have ex : (x b - x a) / T = u + u := by unfold u; ring
  have ey : (y a - y b) / T = v + v := by unfold v; ring
  have both : -contrast x y a b / (2*T) = u + v := by unfold contrast u v; ring
  rw [ex, ey, both, Real.exp_add, Real.exp_add, Real.exp_add]
  nlinarith [sq_nonneg (Real.exp u - Real.exp v)]

theorem nonpositive_bound {T : ℝ} (pos : 0 < T) (different : a ≠ b)
    (weak : contrast x y a b ≤ 0) :
    probability T x a * probability T y b ≤ 1/4 := by
  refine (joint_bound x y a b T different).trans ?_
  have e := Real.one_le_exp_iff.mpr (div_nonneg (neg_nonneg.mpr weak) (by positivity : 0 ≤ 2*T))
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

end

/-- A common shift of the output population cancels. Only the residual
movement of the two rivals can support a changed decision. -/
theorem contrast_le {z ε : ℝ} (h : ∀ i, |x i - y i - z| ≤ ε) :
    contrast x y a b ≤ 2 * ε := by
  unfold contrast
  linarith [(abs_le.mp (h a)).2, (abs_le.mp (h b)).1]

open NERVA.Dynamics.Feedback

/-- If two histories get the same future drive and satisfy the comparison
bounds, keeping *both* correct decisions apart from their swapped rivals
by a fixed positive margin eventually becomes impossible. This does not
rule out different winners at arbitrarily small margins. -/
theorem eventually_loses_margin {α β γ δ ρ R m : ℝ}
    {X Y z : ℕ → ℝ} (s : Comparison α β γ δ X Y)
    (h : Contracts α β γ δ ρ) (hR : 0 ≤ R) (hx : X 0 ≤ R) (hy : Y 0 ≤ ρ * R)
    (u v : ℕ → V → ℝ) (residual : ∀ t i, |u t i - v t i - z t| ≤ Y t)
    (positive : 0 < m) :
    ∀ᶠ t in Filter.atTop, ¬ (m ≤ u t a - u t b ∧ m ≤ v t b - v t a) := by
  filter_upwards [s.eventually_small h hR hx hy positive] with t small
  have bound := contrast_le (u t) (v t) a b (residual t)
  unfold contrast at bound
  rintro ⟨hl, hr⟩
  linarith [small.2]

end
end NERVA.Token.ContextPair
